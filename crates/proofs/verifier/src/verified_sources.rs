//! 编译器依赖路径、规范化及完整源码 checksum 内容的同源规格和实现。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{append_bytes, equal_bytes};

#[path = "verified_continuity.rs"]
pub mod continuity;

/// 只解码实际存在的布尔字段；缺失由 Serde 保留为 None，启用选择归 Verus。
#[cfg(not(verus_keep_ghost))]
fn deserialize_classification_policy<'de, D>(deserializer: D) -> Result<Option<bool>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    <bool as serde::Deserialize<'de>>::deserialize(deserializer).map(Some)
}

/// JSON 适配只保留原数组和可选布尔值，不选择是否启用分类。
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct DecodedSourceRegistry {
    files: Vec<SourceFile>,
    #[serde(default, deserialize_with = "deserialize_classification_policy")]
    require_new_file_classification: Option<bool>,
}

#[cfg(not(verus_keep_ghost))]
impl From<DecodedSourceRegistry> for SourceRegistry {
    fn from(decoded: DecodedSourceRegistry) -> Self {
        source_registry(decoded.files, decoded.require_new_file_classification)
    }
}

verus! {

/// 仅获取指定路径的原字节；准入、路径选择和长度判断由下方实现负责。
pub trait DependencyRead {
    /// A single OS observation may fail or vary across calls.
    spec fn read_observed(&self, path: Seq<u8>, bound: u64, value: Result<Vec<u8>, String>) -> bool;
    fn read(&self, path: &[u8], limit: u64) -> (value: Result<Vec<u8>, String>)
        ensures self.read_observed(path@, limit, value);
}

pub open spec fn dependency_observed(
    contract: &Option<super::OutputContract>, observed: &Option<Result<Vec<u8>, String>>,
    limit: usize,
) -> bool {
    match contract {
        None => observed.is_none(),
        Some(_) => match observed {
            Some(Ok(bytes)) => 0 < limit <= 67_108_864 && bytes.len() <= limit,
            _ => false,
        },
    }
}

pub open spec fn dep_info_path(target: Seq<char>) -> Seq<u8> {
    vstd::utf8::encode_utf8(target) + seq![46u8, 100u8]
}

pub open spec fn dependency_read_result(value: Result<Vec<u8>, String>, limit: usize,
    out: Result<Vec<u8>, String>) -> bool {
    match value {
        Ok(bytes) if bytes.len() > limit => match out { Err(error) => error@ == "E_VERUS_SOURCES: compiler dependency exceeds its bound"@, _ => false },
        _ => out == value,
    }
}

/// 原进程已结束后才获取编译器输出；失败观察仍进入原回执，不替换原进程。
pub fn observe_dependency<I: DependencyRead>(
    contract: &Option<super::OutputContract>, args: &Vec<String>,
    exit: i32, process_failed: bool, limit: usize, io: &I,
) -> (observed: Option<Result<Vec<u8>, String>>)
    ensures observed.is_none() == contract.is_none(),
        match observed {
            Some(Ok(bytes)) => super::verifier_arguments(args@)
                && exit == 0 && !process_failed && 0 < limit <= 67_108_864
                && bytes.len() <= limit,
            _ => true,
        },
        if contract.is_none() { observed.is_none() }
        else if exit != 0 || process_failed || !super::verifier_arguments(args@) {
            match observed { Some(Err(e)) => e@ == "E_VERUS_SOURCES: original compiler process was not successful"@, _ => false }
        } else if limit == 0 || limit > 67_108_864 {
            match observed { Some(Err(e)) => e@ == "E_VERUS_SOURCES: invalid dependency observation bound"@, _ => false }
        } else {
            observed.is_some() && exists|raw: Result<Vec<u8>, String>|
                #[trigger] io.read_observed(dep_info_path(args@[10]@),
                    (limit + 1) as u64, raw) && dependency_read_result(raw, limit, observed.unwrap())
        },
{
    if contract.is_none() { return None; }
    if exit != 0 || process_failed || !super::canonical_verifier_arguments(args) {
        return Some(Err("E_VERUS_SOURCES: original compiler process was not successful".to_string()));
    }
    if limit == 0 || limit > 67_108_864 {
        return Some(Err("E_VERUS_SOURCES: invalid dependency observation bound".to_string()));
    }
    let mut path = Vec::new();
    append_bytes(&mut path, args[10].as_str().as_bytes());
    append_bytes(&mut path, &[46u8, 100u8]);
    let read = io.read(path.as_slice(), limit as u64 + 1);
    let ghost original = read;
    let out = match read {
        Err(error) => Some(Err(error)),
        Ok(bytes) => {
            if bytes.len() > limit {
                Some(Err("E_VERUS_SOURCES: compiler dependency exceeds its bound".to_string()))
            } else { Some(Ok(bytes)) }
        },
    };
    assert(io.read_observed(dep_info_path(args@[10]@),
        (limit + 1) as u64, original));
    assert(dependency_read_result(original, limit, out.unwrap()));
    out
}

pub open spec fn dependency_observation_error(
    contract: &Option<super::OutputContract>, observed: &Option<Result<Vec<u8>, String>>, limit: usize,
) -> Option<Seq<char>> {
    match contract {
        None => if observed.is_some() { Some("E_VERUS_SOURCES: ordinary operation has compiler source evidence"@) } else { None },
        Some(_) => if limit == 0 || limit > 67_108_864 {
            Some("E_VERUS_SOURCES: invalid dependency observation bound"@)
        } else {
            match observed {
                Some(Ok(bytes)) => if bytes.len() > limit {
                    Some("E_VERUS_SOURCES: compiler dependency exceeds its bound"@)
                } else { None },
                _ => Some("E_VERUS_SOURCES: missing or failed original dependency observation"@),
            }
        },
    }
}

pub fn admit_dependency_observation(
    contract: &Option<super::OutputContract>, observed: &Option<Result<Vec<u8>, String>>,
    limit: usize,
) -> (out: Result<(), String>)
    ensures out.is_ok() == dependency_observed(contract, observed, limit),
        match out { Ok(()) => dependency_observation_error(contract, observed, limit).is_none(),
            Err(error) => dependency_observation_error(contract, observed, limit) == Some(error@) },
{
    match contract {
        None => {
            if observed.is_some() {
                Err("E_VERUS_SOURCES: ordinary operation has compiler source evidence".to_string())
            } else { Ok(()) }
        },
        Some(_) => {
            if limit == 0 || limit > 67_108_864 {
                return Err("E_VERUS_SOURCES: invalid dependency observation bound".to_string());
            }
            match observed {
                Some(Ok(bytes)) => if bytes.len() <= limit { Ok(()) }
                    else { Err("E_VERUS_SOURCES: compiler dependency exceeds its bound".to_string()) },
                _ => Err("E_VERUS_SOURCES: missing or failed original dependency observation".to_string()),
            }
        },
    }
}

/// Rust 1.95 的 dep-info 只转义 ASCII 空格。当前有界语法拒绝控制字节和
/// 字面反斜杠，不额外解释 Make 语法。
pub open spec fn dependency_byte(byte: u8) -> bool {
    byte >= 32 && byte != 92 && byte != 127
}

pub open spec fn dependency_word(word: Seq<u8>) -> bool {
    word.len() > 0 && forall|i: int| 0 <= i < word.len() ==> dependency_byte(#[trigger] word[i])
}

pub open spec fn dependency_escape(word: Seq<u8>) -> Seq<u8>
    decreases word.len(),
{
    if word.len() == 0 { Seq::empty() }
    else {
        dependency_escape(word.drop_last())
            + if word.last() == 32 { seq![92u8, 32u8] } else { seq![word.last()] }
    }
}

pub open spec fn dependency_values(paths: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    paths.map(|i: int, path: Vec<u8>| path@)
}

pub open spec fn dependency_encoding(paths: Seq<Seq<u8>>) -> Seq<u8>
    decreases paths.len(),
{
    if paths.len() == 0 { Seq::empty() }
    else {
        dependency_encoding(paths.drop_last())
            + if paths.len() == 1 { Seq::empty() } else { seq![32u8] }
            + dependency_escape(paths.last())
    }
}

pub open spec fn dependency_prefix(paths: Seq<Seq<u8>>, word: Seq<u8>) -> Seq<u8> {
    if paths.len() == 0 { dependency_escape(word) }
    else { dependency_encoding(paths) + seq![32u8] + dependency_escape(word) }
}

proof fn dependency_prefix_push(paths: Seq<Seq<u8>>, word: Seq<u8>, byte: u8)
    ensures dependency_prefix(paths, word.push(byte)) == dependency_prefix(paths, word)
        + if byte == 32 { seq![92u8, 32u8] } else { seq![byte] },
{
    assert(word.push(byte).drop_last() =~= word);
}

proof fn dependency_encoding_push(paths: Seq<Seq<u8>>, word: Seq<u8>)
    ensures dependency_encoding(paths.push(word)) == dependency_prefix(paths, word),
{
    assert(paths.push(word).drop_last() =~= paths);
    assert(paths.push(word).last() == word);
    if paths.len() == 0 {
        assert(paths =~= Seq::<Seq<u8>>::empty());
        assert(dependency_encoding(paths) == Seq::<u8>::empty());
    }
}

/// 明确规定首尾／重复分隔符及未知转义的失败结果；成功路径保留原顺序。
pub open spec fn dependency_scan(
    input: Seq<u8>, paths: Seq<Seq<u8>>, word: Seq<u8>,
) -> Option<Seq<Seq<u8>>>
    decreases input.len(),
{
    if input.len() == 0 {
        if word.len() == 0 { None } else { Some(paths.push(word)) }
    } else if input[0] == 32 {
        if word.len() == 0 { None }
        else { dependency_scan(input.drop_first(), paths.push(word), Seq::empty()) }
    } else if input[0] == 92 {
        if input.len() < 2 || input[1] != 32 { None }
        else { dependency_scan(input.skip(2), paths, word.push(32u8)) }
    } else if !dependency_byte(input[0]) {
        None
    } else {
        dependency_scan(input.drop_first(), paths, word.push(input[0]))
    }
}

pub fn parse_dependency_paths(input: &[u8]) -> (parsed: Option<Vec<Vec<u8>>>)
    ensures
        match parsed {
            None => dependency_scan(input@, Seq::empty(), Seq::empty()).is_none(),
            Some(paths) => {
                let values = dependency_values(paths@);
                dependency_scan(input@, Seq::empty(), Seq::empty()) == Some(values)
                    && values.len() > 0
                    && (forall|i: int| 0 <= i < values.len() ==> dependency_word(#[trigger] values[i]))
                    && dependency_encoding(values) == input@
            },
        },
{
    let mut paths: Vec<Vec<u8>> = Vec::new();
    let mut word: Vec<u8> = Vec::new();
    let mut i = 0;
    assert(dependency_values(paths@) =~= Seq::<Seq<u8>>::empty());
    assert(input@.skip(0) =~= input@);
    while i < input.len()
        invariant
            0 <= i <= input.len(),
            dependency_scan(input@, Seq::empty(), Seq::empty())
                == dependency_scan(input@.skip(i as int), dependency_values(paths@), word@),
            dependency_prefix(dependency_values(paths@), word@) == input@.take(i as int),
            forall|j: int| 0 <= j < paths.len() ==> dependency_word((#[trigger] paths[j])@),
            forall|j: int| 0 <= j < word.len() ==> dependency_byte(#[trigger] word[j]),
        decreases input.len() - i,
    {
        let ghost suffix = input@.skip(i as int);
        let ghost previous_paths = dependency_values(paths@);
        let ghost previous_word = word@;
        let ghost previous_prefix = dependency_prefix(previous_paths, previous_word);
        let byte = input[i];
        if byte == 32 {
            if word.len() == 0 { return None; }
            let ghost previous = dependency_values(paths@);
            let ghost last = word@;
            paths.push(word);
            word = Vec::new();
            assert(dependency_values(paths@) =~= previous.push(last));
            proof { dependency_encoding_push(previous, last); }
            assert(dependency_prefix(dependency_values(paths@), word@)
                == previous_prefix + seq![32u8]);
            assert(input@.take(i + 1) =~= input@.take(i as int).push(byte));
            assert(input@.skip(i + 1) =~= suffix.drop_first());
            i += 1;
        } else if byte == 92 {
            if input.len() - i < 2 || input[i + 1] != 32 { return None; }
            word.push(32u8);
            proof { dependency_prefix_push(previous_paths, previous_word, 32u8); }
            assert(input@.take(i + 2) =~= input@.take(i as int) + seq![92u8, 32u8]);
            assert(input@.skip(i + 2) =~= suffix.skip(2));
            i += 2;
        } else {
            if byte < 32 || byte == 127 { return None; }
            word.push(byte);
            proof { dependency_prefix_push(previous_paths, previous_word, byte); }
            assert(input@.take(i + 1) =~= input@.take(i as int).push(byte));
            assert(input@.skip(i + 1) =~= suffix.drop_first());
            i += 1;
        }
    }
    if word.len() == 0 { return None; }
    let ghost previous = dependency_values(paths@);
    let ghost last = word@;
    assert(input@.skip(i as int) =~= Seq::<u8>::empty());
    assert(input@.take(i as int) =~= input@);
    paths.push(word);
    assert(dependency_values(paths@) =~= previous.push(last));
    proof { dependency_encoding_push(previous, last); }
    assert(dependency_encoding(dependency_values(paths@)) == input@);
    assert(dependency_scan(input@, Seq::empty(), Seq::empty())
        == Some(dependency_values(paths@)));
    assert forall|j: int| 0 <= j < paths.len()
        implies dependency_word((#[trigger] paths[j])@) by {
        if j < previous.len() { assert(paths@[j]@ == previous[j]); }
        else { assert(paths@[j]@ == last); }
    }
    Some(paths)
}

pub open spec fn component_step(parts: Seq<Seq<u8>>, word: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    if word.len() == 0 || word == seq![46u8] { Some(parts) }
    else if word == seq![46u8, 46u8] {
        if parts.len() == 0 { None } else { Some(parts.drop_last()) }
    } else { Some(parts.push(word)) }
}

pub open spec fn path_scan(
    input: Seq<u8>, parts: Seq<Seq<u8>>, word: Seq<u8>,
) -> Option<Seq<Seq<u8>>>
    decreases input.len(),
{
    if input.len() == 0 { component_step(parts, word) }
    else if !dependency_byte(input[0]) { None }
    else if input[0] == 47 {
        match component_step(parts, word) {
            None => None,
            Some(next) => path_scan(input.drop_first(), next, Seq::empty()),
        }
    } else { path_scan(input.drop_first(), parts, word.push(input[0])) }
}

pub open spec fn relative_components(input: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    if input.len() == 0 || input[0] == 47 { None }
    else {
        match path_scan(input, Seq::empty(), Seq::empty()) {
            Some(parts) => if parts.len() == 0 { None } else { Some(parts) },
            None => None,
        }
    }
}

pub open spec fn joined_components(parts: Seq<Seq<u8>>) -> Seq<u8>
    decreases parts.len(),
{
    if parts.len() == 0 { Seq::empty() }
    else {
        joined_components(parts.drop_last())
            + if parts.len() == 1 { Seq::empty() } else { seq![47u8] }
            + parts.last()
    }
}

pub open spec fn normal_component(word: Seq<u8>) -> bool {
    dependency_word(word) && word != seq![46u8] && word != seq![46u8, 46u8]
        && forall|i: int| 0 <= i < word.len() ==> (#[trigger] word[i]) != 47
}

pub fn finish_component(parts: &mut Vec<Vec<u8>>, word: Vec<u8>) -> (accepted: bool)
    requires
        forall|i: int| 0 <= i < old(parts).len() ==> normal_component((#[trigger] old(parts)[i])@),
        forall|i: int| 0 <= i < word.len() ==> dependency_byte(#[trigger] word[i]) && word[i] != 47,
    ensures
        accepted <==> component_step(dependency_values(old(parts)@), word@).is_some(),
        accepted ==> component_step(dependency_values(old(parts)@), word@)
            == Some(dependency_values(final(parts)@)),
        !accepted ==> final(parts)@ == old(parts)@,
        forall|i: int| 0 <= i < final(parts).len() ==> normal_component((#[trigger] final(parts)[i])@),
{
    if word.len() == 0 {
        assert(word@ =~= Seq::<u8>::empty());
        return true;
    }
    if word.len() == 1 && word[0] == 46 {
        assert(word@ =~= seq![46u8]);
        return true;
    }
    if word.len() == 2 && word[0] == 46 && word[1] == 46 {
        assert(word@ =~= seq![46u8, 46u8]);
        if parts.len() == 0 { return false; }
        let ghost before = dependency_values(parts@);
        let _ = parts.pop();
        assert(dependency_values(parts@) =~= before.drop_last());
    } else {
        assert(word@ != seq![46u8] && word@ != seq![46u8, 46u8]);
        let ghost before = dependency_values(parts@);
        let ghost last = word@;
        parts.push(word);
        assert(dependency_values(parts@) =~= before.push(last));
    }
    true
}

/// 只做 POSIX 词法规范化。文件系统别名、符号链接及固定源码字节绑定
/// 仍由实际获取接口和消费链负责。
pub fn normalize_relative_path(input: &[u8]) -> (normalized: Option<Vec<u8>>)
    ensures
        match normalized {
            None => relative_components(input@).is_none(),
            Some(path) => relative_components(input@).is_some()
                && path@ == joined_components(relative_components(input@).unwrap())
                && path.len() > 0,
        },
{
    if input.len() == 0 || input[0] == 47 { return None; }
    let mut parts: Vec<Vec<u8>> = Vec::new();
    let mut word: Vec<u8> = Vec::new();
    let mut i = 0;
    assert(dependency_values(parts@) =~= Seq::<Seq<u8>>::empty());
    assert(input@.skip(0) =~= input@);
    while i < input.len()
        invariant
            0 <= i <= input.len(), input.len() > 0, input@[0] != 47,
            path_scan(input@, Seq::empty(), Seq::empty())
                == path_scan(input@.skip(i as int), dependency_values(parts@), word@),
            forall|j: int| 0 <= j < parts.len() ==> normal_component((#[trigger] parts[j])@),
            forall|j: int| 0 <= j < word.len() ==> dependency_byte(#[trigger] word[j]) && word[j] != 47,
        decreases input.len() - i,
    {
        let byte = input[i];
        if byte < 32 || byte == 92 || byte == 127 { return None; }
        if byte == 47 {
            if !finish_component(&mut parts, word) { return None; }
            word = Vec::new();
        } else { word.push(byte); }
        assert(input@.skip(i as int).drop_first() =~= input@.skip(i + 1));
        i += 1;
    }
    assert(input@.skip(i as int) =~= Seq::<u8>::empty());
    if !finish_component(&mut parts, word) || parts.len() == 0 { return None; }
    assert(relative_components(input@) == Some(dependency_values(parts@)));
    let mut path = Vec::new();
    let mut j = 0;
    assert(dependency_values(parts@.take(0)) =~= Seq::<Seq<u8>>::empty());
    while j < parts.len()
        invariant 0 <= j <= parts.len(), parts.len() > 0,
            forall|k: int| 0 <= k < parts.len() ==> normal_component((#[trigger] parts[k])@),
            path@ == joined_components(dependency_values(parts@.take(j as int))),
        decreases parts.len() - j,
    {
        if j > 0 { path.push(47u8); }
        append_bytes(&mut path, parts[j].as_slice());
        proof {
            let prefix = dependency_values(parts@.take(j + 1));
            assert(prefix.drop_last() =~= dependency_values(parts@.take(j as int)));
            assert(prefix.last() == parts@[j as int]@);
        }
        j += 1;
    }
    assert(parts@.take(j as int) =~= parts@);
    assert(normal_component(parts@[parts.len() - 1]@));
    assert(dependency_values(parts@).last() == parts@[parts.len() - 1]@);
    Some(path)
}

pub open spec fn prefix_at(input: Seq<u8>, start: int, prefix: Seq<u8>) -> bool {
    0 <= start <= input.len() && prefix.len() <= input.len() - start
        && input.subrange(start, start + prefix.len()) == prefix
}

pub fn matches_at(input: &[u8], start: usize, prefix: &[u8]) -> (matched: bool)
    ensures matched <==> prefix_at(input@, start as int, prefix@),
{
    if start > input.len() || prefix.len() > input.len() - start { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant
            start <= input.len(), prefix.len() <= input.len() - start,
            0 <= i <= prefix.len(),
            forall|j: int| 0 <= j < i ==> input@[start + j] == prefix@[j],
        decreases prefix.len() - i,
    {
        if input[start + i] != prefix[i] { return false; }
        i += 1;
    }
    assert(input@.subrange(start as int, start + prefix.len()) =~= prefix@);
    true
}

pub fn copy_range(input: &[u8], start: usize, end: usize) -> (bytes: Vec<u8>)
    requires start <= end <= input.len(),
    ensures bytes@ == input@.subrange(start as int, end as int),
{
    let mut bytes = Vec::new();
    let mut i = start;
    while i < end
        invariant start <= i <= end <= input.len(),
            bytes@ == input@.subrange(start as int, i as int),
        decreases end - i,
    {
        bytes.push(input[i]);
        assert(input@.subrange(start as int, i + 1)
            =~= input@.subrange(start as int, i as int).push(input[i as int]));
        i += 1;
    }
    bytes
}

pub open spec fn next_byte(input: Seq<u8>, start: int, byte: u8) -> int
    recommends 0 <= start <= input.len(),
    decreases input.len() - start,
{
    if start >= input.len() || input[start] == byte { start }
    else { next_byte(input, start + 1, byte) }
}

pub fn find_byte(input: &[u8], start: usize, byte: u8) -> (end: usize)
    requires start <= input.len(),
    ensures start <= end <= input.len(),
        end == next_byte(input@, start as int, byte),
        end < input.len() ==> input@[end as int] == byte,
        forall|j: int| start <= j < end ==> input@[j] != byte,
{
    let mut i = start;
    while i < input.len()
        invariant start <= i <= input.len(),
            next_byte(input@, start as int, byte) == next_byte(input@, i as int, byte),
            forall|j: int| start <= j < i ==> input@[j] != byte,
        decreases input.len() - i,
    {
        if input[i] == byte { return i; }
        i += 1;
    }
    i
}

pub open spec fn decimal_text(value: nat) -> Seq<u8>
    decreases value,
{
    if value < 10 { seq![(value + 48) as u8] }
    else { decimal_text(value / 10).push((value % 10 + 48) as u8) }
}

/// 递归按预期 u64 的十进制位数终止；不解析任意输入数字，也不截断或回绕。
pub fn decimal_bytes(value: u64) -> (bytes: Vec<u8>)
    ensures bytes@ == decimal_text(value as nat),
    decreases value,
{
    if value < 10 {
        vec![value as u8 + 48]
    } else {
        let mut bytes = decimal_bytes(value / 10);
        bytes.push((value % 10) as u8 + 48);
        bytes
    }
}

pub fn encode_path(path: &[u8]) -> (encoded: Vec<u8>)
    ensures encoded@ == dependency_escape(path@),
{
    let mut encoded = Vec::new();
    let mut i = 0;
    while i < path.len()
        invariant 0 <= i <= path.len(), encoded@ == dependency_escape(path@.take(i as int)),
        decreases path.len() - i,
    {
        if path[i] == 32 { encoded.push(92u8); }
        encoded.push(path[i]);
        assert(path@.take(i + 1) =~= path@.take(i as int).push(path[i as int]));
        assert(path@.take(i + 1).drop_last() =~= path@.take(i as int));
        i += 1;
    }
    assert(path@.take(i as int) =~= path@);
    encoded
}

pub open spec fn target_prefix(output: Seq<u8>) -> Seq<u8> {
    output + seq![46u8, 100u8, 58u8, 32u8]
}

pub open spec fn first_header_separator(input: Seq<u8>, at: int) -> Option<int>
    recommends 0 <= at <= input.len(),
    decreases input.len() - at,
{
    if at < 0 || at >= input.len() || input[at] == 10 { None }
    else if prefix_at(input, at, seq![46u8, 100u8, 58u8, 32u8]) { Some(at) }
    else { first_header_separator(input, at + 1) }
}

pub open spec fn header_word(input: Seq<u8>) -> Option<Seq<u8>> {
    match first_header_separator(input, 0) {
        Some(end) if end > 0 => Some(input.take(end)),
        _ => None,
    }
}

/// rustc writes its target spelling literally. Escaping applies to source words after the separator.
pub fn compiler_header_stem(input: &[u8]) -> (stem: Option<Vec<u8>>)
    ensures (match stem { None => None, Some(word) => Some(word@) }) == header_word(input@),
{
    let mut end = 0usize;
    while end < input.len()
        invariant end <= input.len(), first_header_separator(input@, 0) == first_header_separator(input@, end as int),
        decreases input.len() - end,
    {
        if input[end] == 10 { return None; }
        if matches_at(input, end, &[46u8, 100u8, 58u8, 32u8]) {
            if end == 0 { return None; }
            let prefix = copy_range(input, 0, end);
            assert(prefix@ =~= input@.take(end as int));
            return Some(prefix);
        }
        end += 1;
    }
    None
}

pub open spec fn compiler_paths(input: Seq<u8>, output: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    let prefix = target_prefix(output);
    if !prefix_at(input, 0, prefix) { None }
    else {
        let end = next_byte(input, prefix.len() as int, 10u8);
        if end < prefix.len() || end >= input.len() { None }
        else { dependency_scan(input.subrange(prefix.len() as int, end), Seq::empty(), Seq::empty()) }
    }
}

/// 读取首个编译目标的依赖列表；完整规则与 checksum 另由
/// matches_dependency_content 精确核对。
pub fn compiler_dependency_paths(input: &[u8], output: &[u8]) -> (parsed: Option<Vec<Vec<u8>>>)
    ensures
        match parsed {
            None => compiler_paths(input@, output@).is_none(),
            Some(paths) => compiler_paths(input@, output@) == Some(dependency_values(paths@))
                && paths.len() > 0
                && (forall|i: int| 0 <= i < paths.len() ==> dependency_word((#[trigger] paths[i])@)),
        },
{
    let mut prefix = Vec::new();
    append_bytes(&mut prefix, output);
    append_bytes(&mut prefix, &[46u8, 100u8, 58u8, 32u8]);
    assert(prefix@ =~= target_prefix(output@));
    if !matches_at(input, 0, prefix.as_slice()) { return None; }
    let end = find_byte(input, prefix.len(), 10u8);
    if end == input.len() { return None; }
    let list = copy_range(input, prefix.len(), end);
    assert(compiler_paths(input@, output@) == dependency_scan(list@, Seq::empty(), Seq::empty()));
    let parsed = parse_dependency_paths(list.as_slice());
    proof {
        if let Some(paths) = &parsed {
            assert forall|i: int| 0 <= i < paths.len() implies dependency_word((#[trigger] paths[i])@) by {
                assert(paths@[i]@ == dependency_values(paths@)[i]);
            }
        }
    }
    parsed
}

/// Read the literal compiler target and its ordered source list from the same first rule.
pub fn compiler_dependency_header(input: &[u8]) -> (header: Option<(Vec<u8>, Vec<Vec<u8>>)>)
    ensures match header {
        Some((stem, paths)) => header_word(input@) == Some(stem@)
            && compiler_paths(input@, stem@) == Some(dependency_values(paths@)),
        None => match header_word(input@) {
            None => true,
            Some(stem) => compiler_paths(input@, stem).is_none(),
        },
    },
{
    let stem = compiler_header_stem(input)?;
    let paths = compiler_dependency_paths(input, stem.as_slice())?;
    Some((stem, paths))
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct SourceBinding {
    pub path: Vec<u8>,
    pub sha256: Vec<u8>,
    pub length: u64,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(from = "DecodedSourceRegistry"))]
pub struct SourceRegistry {
    pub files: SourceFiles,
}

/// 分类开关与它约束的库存一同交给证明计划，调用方不能只转交文件数组而丢失政策。
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SourceFiles {
    pub entries: Vec<SourceFile>,
    pub require_new_file_classification: Option<bool>,
}

pub fn source_registry(entries: Vec<SourceFile>, policy: Option<bool>) -> (registry: SourceRegistry)
    ensures registry.files.entries == entries, registry.files.require_new_file_classification == policy,
{
    SourceRegistry { files: SourceFiles { entries, require_new_file_classification: policy } }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize))]
pub struct SourceFile {
    pub path: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub verification: Option<SourceVerification>,
}

/// 缺少声明仍是未知覆盖；数据声明不授予任何仓内函数受信例外。
#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum SourceRole {
    Program,
    NativeProgram,
    NativeTest,
    Specification,
    Data,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct SourceVerification {
    pub role: SourceRole,
    pub roots: Vec<SourceProofRoot>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct SourceProofRoot {
    pub path: String,
    pub operation: String,
}

pub open spec fn canonical_source_path(path: Seq<u8>) -> bool {
    relative_components(path).is_some()
        && joined_components(relative_components(path).unwrap()) == path
}

pub fn canonical_source_name(path: &str) -> (valid: bool)
    ensures valid == canonical_source_path(vstd::utf8::encode_utf8(path@)),
{
    let bytes = path.as_bytes();
    match normalize_relative_path(bytes) {
        None => false,
        Some(normalized) => equal_bytes(normalized.as_slice(), bytes),
    }
}

pub open spec fn proof_root_declaration_valid(root: &SourceProofRoot) -> bool {
    canonical_source_path(vstd::utf8::encode_utf8(root.path@)) && root.operation@.len() > 0
}

pub open spec fn distinct_proof_root(roots: Seq<SourceProofRoot>, index: int) -> bool {
    forall|j: int| 0 <= j < index ==> (#[trigger] roots[j]).path@ != roots[index].path@
}

pub open spec fn source_declaration_valid(file: &SourceFile) -> bool {
    match &file.verification {
        None => true,
        Some(declaration) => match &declaration.role {
            SourceRole::Data => declaration.roots.len() == 0,
            SourceRole::Program | SourceRole::NativeProgram | SourceRole::NativeTest | SourceRole::Specification => declaration.roots.len() > 0
                && forall|i: int| 0 <= i < declaration.roots.len() ==>
                    proof_root_declaration_valid(#[trigger] &declaration.roots[i])
                        && distinct_proof_root(declaration.roots@, i),
        },
    }
}

fn distinct_source_root(roots: &Vec<SourceProofRoot>, index: usize) -> (distinct: bool)
    requires index < roots.len(),
    ensures distinct == distinct_proof_root(roots@, index as int),
{
    let mut j = 0;
    while j < index
        invariant 0 <= j <= index < roots.len(),
            forall|k: int| 0 <= k < j ==> (#[trigger] roots[k]).path@ != roots[index as int].path@,
        decreases index - j,
    {
        if super::equal_text(roots[j].path.as_str(), roots[index].path.as_str()) {
            return false;
        }
        j += 1;
    }
    true
}

/// registration 消费此同源判断；声明有效不等于证明已经执行或覆盖完整。
pub fn valid_source_declaration(file: &SourceFile) -> (valid: bool)
    ensures valid == source_declaration_valid(file),
{
    let declaration = match &file.verification { None => { return true; }, Some(value) => value };
    match &declaration.role {
        SourceRole::Data => { return declaration.roots.len() == 0; },
        SourceRole::Program | SourceRole::NativeProgram | SourceRole::NativeTest | SourceRole::Specification => {},
    }
    if declaration.roots.len() == 0 { return false; }
    let mut i = 0;
    let mut valid = true;
    while i < declaration.roots.len()
        invariant 0 <= i <= declaration.roots.len(), declaration.roots.len() > 0,
            valid == (forall|j: int| 0 <= j < i ==>
                proof_root_declaration_valid(#[trigger] &declaration.roots[j])
                    && distinct_proof_root(declaration.roots@, j)),
        decreases declaration.roots.len() - i,
    {
        let root = &declaration.roots[i];
        assert(root.path@ == declaration.roots@[i as int].path@);
        assert(root.operation@ == declaration.roots@[i as int].operation@);
        let operation_empty = root.operation.as_str().is_empty();
        let current = canonical_source_name(root.path.as_str())
            && !operation_empty
            && distinct_source_root(&declaration.roots, i);
        assert(operation_empty == (root.operation@.len() == 0));
        assert(current == (proof_root_declaration_valid(
            &declaration.roots[i as int])
            && distinct_proof_root(declaration.roots@, i as int)));
        valid = valid && current;
        i += 1;
    }
    valid
}

pub fn validate_source_declaration(file: &SourceFile) -> (out: Result<(), String>)
    ensures out.is_ok() == source_declaration_valid(file),
        match out {
            Err(message) => message@ == "E_VERUS_COVERAGE: invalid file proof declaration"@,
            Ok(()) => true,
        },
{
    if valid_source_declaration(file) { Ok(()) }
    else { Err("E_VERUS_COVERAGE: invalid file proof declaration".to_string()) }
}

/// 适配器只提供解码、固定候选字节、原模式和摘要观察，不能在此接口内决定准入。
pub trait CandidateSourceRead {
    fn text(&self, path: &[u8]) -> Result<String, String>;
    fn mode(&self, path: &str) -> Option<String>;
    /// 按输入顺序返回全部原字节；调用方独立核对数量及逐项摘要。
    fn blobs(&self, paths: &Vec<String>) -> Result<Vec<Vec<u8>>, String>;
    fn digest(&self, bytes: &[u8]) -> Vec<u8>;
}

pub struct SourceAdmission {
    pub compiled: Vec<SourceBinding>,
    pub candidate: Vec<SourceBinding>,
    pub modes: Vec<String>,
}

pub open spec fn registered_source(files: Seq<SourceFile>, path: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < files.len()
        && vstd::utf8::encode_utf8((#[trigger] files[i]).path@) == path
}

pub fn source_is_registered(files: &Vec<SourceFile>, path: &[u8]) -> (found: bool)
    ensures found == registered_source(files@, path@),
{
    let mut i = 0;
    while i < files.len()
        invariant 0 <= i <= files.len(),
            forall|j: int| 0 <= j < i ==>
                vstd::utf8::encode_utf8((#[trigger] files[j]).path@) != path@,
        decreases files.len() - i,
    {
        if equal_bytes(files[i].path.as_str().as_bytes(), path) { return true; }
        i += 1;
    }
    false
}

pub open spec fn regular_mode(mode: Seq<char>) -> bool {
    mode == "100644"@ || mode == "100755"@
}

pub open spec fn admission_matches(
    admission: &SourceAdmission, args: Seq<String>, dependency: Seq<u8>, files: Seq<SourceFile>,
) -> bool {
    super::verifier_arguments(args)
        && source_metadata_admitted(admission.compiled@, admission.candidate@,
            vstd::utf8::encode_utf8(args[8]@))
        && dependency_content_matches(dependency, vstd::utf8::encode_utf8(args[10]@), admission.compiled@)
        && admission.candidate.len() == admission.modes.len()
        && (forall|i: int| 0 <= i < admission.candidate.len() ==>
            registered_source(files, (#[trigger] admission.candidate[i]).path@)
                && regular_mode(admission.modes[i]@))
}

/// 真实本地判官和离线汇总共用此入口。所有路径、注册成员、模式、完整内容和
/// 失败分支都在此证明根内；固定候选的字节获取仍经现役 Git 观察接口。
pub fn bind_compiler_sources<I: CandidateSourceRead>(
    args: &Vec<String>,
    observed: &Option<Result<Vec<u8>, String>>, registry: &Result<SourceRegistry, String>, io: &I,
) -> (out: Result<Option<SourceAdmission>, String>)
    ensures match out {
        Ok(None) => observed.is_none(),
        Ok(Some(admission)) => match (registry, observed) {
                (Ok(registry), Some(Ok(bytes))) => admission_matches(&admission, args@, bytes@, registry.files.entries@),
                _ => false,
            },
        Err(_) => true,
    },
{
    // 组合入口先核合同与观察的有无；此层不复制合同或按名称推断操作。
    if observed.is_none() { return Ok(None); }
    if !super::canonical_verifier_arguments(args) {
        return Err("E_VERUS_SOURCES: verifier arguments differ from the registered invocation".to_string());
    }
    let bytes = match observed {
        Some(Ok(bytes)) => bytes,
        _ => { return Err("E_VERUS_SOURCES: missing or failed original dependency observation".to_string()); },
    };
    let registry = match registry {
        Ok(value) => value,
        Err(error) => { return Err(error.clone()); },
    };
    let output = args[10].as_str();
    let paths = match compiler_dependency_paths(bytes.as_slice(), output.as_bytes()) {
        Some(paths) => paths,
        None => { return Err("E_VERUS_SOURCES: invalid compiler dependency target".to_string()); },
    };
    let mut names: Vec<String> = Vec::new();
    let mut normalized_paths: Vec<Vec<u8>> = Vec::new();
    let mut modes: Vec<String> = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant 0 <= i <= paths.len(),
            names.len() == i, normalized_paths.len() == i, modes.len() == i,
            forall|j: int| 0 <= j < i ==>
                registered_source(registry.files.entries@, (#[trigger] normalized_paths[j])@)
                    && regular_mode(modes[j]@),
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let normalized = match normalize_relative_path(path.as_slice()) {
            Some(path) => path,
            None => { return Err("E_VERUS_SOURCES: compiler source escapes the relative path domain".to_string()); },
        };
        let name = match io.text(normalized.as_slice()) {
            Ok(name) => name,
            Err(error) => { return Err(error); },
        };
        if !equal_bytes(name.as_str().as_bytes(), normalized.as_slice())
            || !source_is_registered(&registry.files.entries, normalized.as_slice()) {
            return Err("E_VERUS_SOURCES: source is not an explicit candidate file".to_string());
        }
        let mode = match io.mode(name.as_str()) {
            Some(mode) => mode,
            None => { return Err("E_VERUS_SOURCES: source is absent from the fixed candidate".to_string()); },
        };
        if !super::identifiers::equal_text(mode.as_str(), "100644")
            && !super::identifiers::equal_text(mode.as_str(), "100755") {
            return Err("E_VERUS_SOURCES: candidate source is not a regular file".to_string());
        }
        names.push(name);
        normalized_paths.push(normalized);
        modes.push(mode);
        i += 1;
    }
    let contents = match io.blobs(&names) {
        Ok(contents) => contents,
        Err(error) => { return Err(error); },
    };
    if contents.len() != paths.len() {
        return Err("E_VERUS_SOURCES: candidate source response count mismatch".to_string());
    }
    let mut compiled: Vec<SourceBinding> = Vec::new();
    let mut candidate: Vec<SourceBinding> = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant 0 <= i <= paths.len(),
            compiled.len() == i, candidate.len() == i,
            names.len() == paths.len(), normalized_paths.len() == paths.len(),
            modes.len() == paths.len(), contents.len() == paths.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] candidate[j]).path@ == normalized_paths[j]@,
        decreases paths.len() - i,
    {
        let content = &contents[i];
        let path = &paths[i];
        let normalized = copy_range(normalized_paths[i].as_slice(), 0, normalized_paths[i].len());
        let digest = io.digest(content.as_slice());
        if !super::identifiers::valid_digest(digest.as_slice()) {
            return Err("E_VERUS_SOURCES: invalid observed source digest".to_string());
        }
        let length = content.len() as u64;
        let raw_path = copy_range(path.as_slice(), 0, path.len());
        let raw_digest = copy_range(digest.as_slice(), 0, digest.len());
        compiled.push(SourceBinding { path: raw_path, sha256: raw_digest, length });
        candidate.push(SourceBinding { path: normalized, sha256: digest, length });
        i += 1;
    }
    if !admit_source_metadata(&compiled, &candidate, args[8].as_str().as_bytes())
        || !matches_dependency_content(bytes.as_slice(), output.as_bytes(), &compiled) {
        return Err("E_VERUS_SOURCES: fixed source metadata or compiler checksums differ".to_string());
    }
    Ok(Some(SourceAdmission { compiled, candidate, modes }))
}


pub struct CoverageError<'a> {
    pub message: &'static str,
    pub path: &'a str,
}

impl<'a> CoverageError<'a> {
    pub open spec fn view(&self) -> (Seq<char>, Seq<char>) {
        (self.message@, self.path@)
    }

    /// 标准格式化是唯一外部边界；错误原因和完整路径由已证明分支选择。
    pub fn render<F: Fn(&str, &str) -> String>(self, format_error: F) -> (out: String)
        requires forall|message: &str, path: &str| format_error.requires((message, path)),
        ensures format_error.ensures((self.message, self.path), out),
    {
        format_error(self.message, self.path)
    }
}

pub open spec fn previous_file(files: Seq<SourceFile>, path: Seq<char>, end: int) -> bool {
    exists|i: int| 0 <= i < end && (#[trigger] files[i]).path@ == path
}

pub open spec fn previously_classified(files: Seq<SourceFile>, path: Seq<char>, end: int) -> bool {
    exists|i: int| 0 <= i < end && (#[trigger] files[i]).path@ == path
        && files[i].verification.is_some()
}

pub open spec fn proof_bearing(file: &SourceFile) -> bool {
    match &file.verification {
        Some(declaration) => matches!(declaration.role, SourceRole::Program | SourceRole::Specification),
        None => false,
    }
}

pub open spec fn data_classification(file: &SourceFile) -> bool {
    match &file.verification {
        Some(declaration) => matches!(declaration.role, SourceRole::Data),
        None => false,
    }
}

pub open spec fn native_program(file: &SourceFile) -> bool {
    match &file.verification {
        Some(declaration) => matches!(declaration.role, SourceRole::NativeProgram | SourceRole::NativeTest),
        None => false,
    }
}
pub open spec fn previous_obligation(files: Seq<SourceFile>, path: Seq<char>, native: bool) -> bool {
    exists|i: int| 0 <= i < files.len() && (#[trigger] files[i]).path@ == path
        && (if native { native_program(&files[i]) } else { proof_bearing(&files[i]) })
}

fn had_source_obligation(files: &Vec<SourceFile>, path: &str, native: bool) -> (found: bool)
    ensures found == previous_obligation(files@, path@, native),
{
    let mut i = 0;
    while i < files.len()
        invariant 0 <= i <= files.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] files[j]).path@ != path@
                || !(if native { native_program(&files[j]) } else { proof_bearing(&files[j]) }),
        decreases files.len() - i,
    {
        let file = &files[i];
        if super::equal_text(file.path.as_str(), path) {
            if let Some(declaration) = &file.verification {
                if (native && matches!(declaration.role, SourceRole::NativeProgram | SourceRole::NativeTest))
                    || (!native && matches!(declaration.role, SourceRole::Program | SourceRole::Specification)) {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn classification_history(files: &Vec<SourceFile>, path: &str) -> (history: (bool, bool))
    ensures history.0 == previous_file(files@, path@, files.len() as int),
        history.1 == previously_classified(files@, path@, files.len() as int),
{
    let mut found = false;
    let mut classified = false;
    let mut i = 0;
    while i < files.len()
        invariant 0 <= i <= files.len(),
            found == previous_file(files@, path@, i as int),
            classified == previously_classified(files@, path@, i as int),
        decreases files.len() - i,
    {
        if super::equal_text(files[i].path.as_str(), path) {
            found = true;
            classified = classified || files[i].verification.is_some();
        }
        i += 1;
    }
    (found, classified)
}

pub open spec fn history_path(file: &SourceFile, evidence: &continuity::Continuity) -> Seq<char> {
    match evidence.origin_value(file.path@) { Some(path) => path, None => file.path@ }
}

pub open spec fn classification_file_error(
    file: &SourceFile, previous: Seq<SourceFile>, evidence: &continuity::Continuity,
) -> Option<Seq<char>> {
    let origin = history_path(file, evidence);
    if data_classification(file) && (previous_obligation(previous, file.path@, false) || previous_obligation(previous, origin, false)
        || previous_obligation(previous, file.path@, true) || previous_obligation(previous, origin, true)) {
        Some("E_VERUS_COVERAGE: proof-bearing file was reclassified as data: "@)
    } else if native_program(file) && (previous_obligation(previous, file.path@, false)
        || previous_obligation(previous, origin, false)) {
        Some("E_VERUS_COVERAGE: formal source was reclassified as native: "@)
    } else if file.verification.is_none() {
        if !previous_file(previous, file.path@, previous.len() as int) && !evidence.preserves(file.path@) {
            Some("E_VERUS_COVERAGE: new file lacks explicit verification classification: "@)
        } else if previously_classified(previous, file.path@, previous.len() as int)
            || previously_classified(previous, origin, previous.len() as int) {
            Some("E_VERUS_COVERAGE: existing verification classification was removed: "@)
        } else { None }
    } else if !source_declaration_valid(file)
        && !previous_file(previous, file.path@, previous.len() as int) {
        Some("E_VERUS_COVERAGE: invalid new file proof declaration: "@)
    } else { None }
}

fn validate_file_classification<'a>(
    file: &'a SourceFile, previous: &Vec<SourceFile>, evidence: &continuity::Continuity,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => classification_file_error(file, previous@, evidence).is_none(),
        Err(error) => classification_file_error(file, previous@, evidence) == Some(error.message@)
            && error.path@ == file.path@,
    },
{
    let origin = match evidence.origin(file.path.as_str()) {
        Some(path) => path,
        None => file.path.as_str(),
    };
    if let Some(declaration) = &file.verification {
        if matches!(declaration.role, SourceRole::Data)
            && (had_source_obligation(previous, file.path.as_str(), false) || had_source_obligation(previous, origin, false)
                || had_source_obligation(previous, file.path.as_str(), true) || had_source_obligation(previous, origin, true)) {
            return Err(CoverageError {
                message: "E_VERUS_COVERAGE: proof-bearing file was reclassified as data: ",
                path: file.path.as_str(),
            });
        }
        if matches!(declaration.role, SourceRole::NativeProgram | SourceRole::NativeTest)
            && (had_source_obligation(previous, file.path.as_str(), false) || had_source_obligation(previous, origin, false)) {
            return Err(CoverageError {
                message: "E_VERUS_COVERAGE: formal source was reclassified as native: ",
                path: file.path.as_str(),
            });
        }
    }
    if file.verification.is_some() && valid_source_declaration(file) { return Ok(()); }
    let history = classification_history(previous, file.path.as_str());
    let prior = classification_history(previous, origin);
    if file.verification.is_none() {
        if !history.0 && !evidence.preserved(file.path.as_str()) {
            return Err(CoverageError { message: "E_VERUS_COVERAGE: new file lacks explicit verification classification: ",
                path: file.path.as_str() });
        }
        if history.1 || prior.1 {
            return Err(CoverageError { message: "E_VERUS_COVERAGE: existing verification classification was removed: ",
                path: file.path.as_str() });
        }
    } else if !history.0 {
        return Err(CoverageError { message: "E_VERUS_COVERAGE: invalid new file proof declaration: ",
            path: file.path.as_str() });
    }
    Ok(())
}

pub open spec fn classifications_error(
    files: Seq<SourceFile>, previous: Seq<SourceFile>, evidence: &continuity::Continuity, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases files.len() - index,
{
    if index < 0 || index >= files.len() { None }
    else {
        match classification_file_error(&files[index], previous, evidence) {
            Some(message) => Some((message, files[index].path@)),
            None => classifications_error(files, previous, evidence, index + 1),
        }
    }
}

pub open spec fn registry_classification_error(
    current: &SourceRegistry, previous: Result<Option<&SourceRegistry>, &str>, evidence: &continuity::Continuity,
) -> Option<(Seq<char>, Seq<char>)> {
    let enabled = matches!(current.files.require_new_file_classification, Some(true));
    match previous {
        Err(message) => Some(("E_VERUS_COVERAGE: base file classifications unavailable: "@, message@)),
        Ok(None) => if enabled { classifications_error(current.files.entries@, Seq::empty(), evidence, 0) } else { None },
        Ok(Some(base)) => {
            if enabled { classifications_error(current.files.entries@, base.files.entries@, evidence, 0) }
            else if matches!(base.files.require_new_file_classification, Some(true)) {
                Some(("E_VERUS_COVERAGE: existing classification requirement cannot be disabled: "@,
                    "require_new_file_classification"@))
            } else { None }
        },
    }
}

/// 固定基线启用后，候选不得关闭分类检查；新行必须分类，已有分类不得退回未知。
/// 未分类存量仍未知，完整生产调用对应继续由各自的证明与原结果负责。
pub fn validate_file_classifications<'a>(
    current: &'a SourceRegistry, previous: Result<Option<&SourceRegistry>, &'a str>, evidence: &continuity::Continuity,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => registry_classification_error(current, previous, evidence).is_none(),
        Err(error) => registry_classification_error(current, previous, evidence) == Some(error.view()),
    },
{
    let empty = Vec::new();
    let enabled = matches!(current.files.require_new_file_classification, Some(true));
    let base = match previous {
        Err(message) => {
            return Err(CoverageError { message: "E_VERUS_COVERAGE: base file classifications unavailable: ",
                path: message });
        },
        Ok(None) => &empty,
        Ok(Some(base)) => {
            if !enabled && matches!(base.files.require_new_file_classification, Some(true)) {
                return Err(CoverageError {
                    message: "E_VERUS_COVERAGE: existing classification requirement cannot be disabled: ",
                    path: "require_new_file_classification",
                });
            }
            &base.files.entries
        },
    };
    if !enabled { return Ok(()); }
    assert(registry_classification_error(current, previous, evidence)
        == classifications_error(current.files.entries@, base@, evidence, 0));
    let mut i = 0;
    while i < current.files.entries.len()
        invariant 0 <= i <= current.files.entries.len(),
            registry_classification_error(current, previous, evidence)
                == classifications_error(current.files.entries@, base@, evidence, i as int),
        decreases current.files.entries.len() - i,
    {
        reveal_with_fuel(classifications_error, 2);
        match validate_file_classification(&current.files.entries[i], base, evidence) {
            Ok(()) => {},
            Err(error) => { return Err(error); },
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn file_binding_error(
    file: &SourceFile, operation: Seq<char>, invoked: Seq<char>,
    candidate: Seq<SourceBinding>, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases match &file.verification {
        Some(declaration) => declaration.roots.len() - index,
        None => 0int,
    },
{
    match &file.verification {
        None => None,
        Some(declaration) => {
            if index < 0 || index >= declaration.roots.len() { None }
            else if declaration.roots[index].operation@ == operation
                && declaration.roots[index].path@ != invoked {
                Some(("E_VERUS_COVERAGE: declared root differs from the invoked root: "@, file.path@))
            } else if declaration.roots[index].operation@ == operation
                && !listed_source_path(candidate,
                    vstd::utf8::encode_utf8(file.path@), candidate.len() as int) {
                Some(("E_VERUS_COVERAGE: declared file is absent from compiler sources: "@, file.path@))
            } else {
                file_binding_error(file, operation, invoked, candidate, index + 1)
            }
        },
    }
}

fn bind_file_roots<'a>(
    file: &'a SourceFile, operation: &str, invoked: &str, candidate: &Vec<SourceBinding>,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => file_binding_error(file, operation@, invoked@, candidate@, 0).is_none(),
        Err(message) => file_binding_error(file, operation@, invoked@, candidate@, 0)
            == Some(message.view()),
    },
{
    reveal_with_fuel(file_binding_error, 2);
    let declaration = match &file.verification { None => { return Ok(()); }, Some(value) => value };
    let mut i = 0;
    while i < declaration.roots.len()
        invariant 0 <= i <= declaration.roots.len(),
            file.verification.is_some(), file.verification.unwrap() == *declaration,
            file_binding_error(file, operation@, invoked@, candidate@, 0)
                == file_binding_error(file, operation@, invoked@, candidate@, i as int),
        decreases declaration.roots.len() - i,
    {
        if super::identifiers::equal_text(declaration.roots[i].operation.as_str(), operation) {
            if !super::identifiers::equal_text(declaration.roots[i].path.as_str(), invoked) {
                return Err(CoverageError { message: "E_VERUS_COVERAGE: declared root differs from the invoked root: ",
                    path: file.path.as_str() });
            }
            if !contains_source_path(candidate, file.path.as_str().as_bytes(), candidate.len()) {
                return Err(CoverageError { message: "E_VERUS_COVERAGE: declared file is absent from compiler sources: ",
                    path: file.path.as_str() });
            }
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn binding_error(
    files: Seq<SourceFile>, operation: Seq<char>, invoked: Seq<char>,
    candidate: Seq<SourceBinding>, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases files.len() - index,
{
    if index < 0 || index >= files.len() { None }
    else {
        match file_binding_error(&files[index], operation, invoked, candidate, 0) {
            Some(error) => Some(error),
            None => binding_error(files, operation, invoked, candidate, index + 1),
        }
    }
}

/// 只核对本次操作的已有声明；未知文件不因此取得证明资格。
/// 根必须等于实际调用根，文件必须属于已绑定的候选编译源码。
pub fn bind_registered_roots<'a>(
    files: &'a Vec<SourceFile>, operation: &str, invoked: &str, candidate: &Vec<SourceBinding>,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => binding_error(files@, operation@, invoked@, candidate@, 0).is_none(),
        Err(message) => binding_error(files@, operation@, invoked@, candidate@, 0) == Some(message.view()),
    },
{
    let mut i = 0;
    while i < files.len()
        invariant 0 <= i <= files.len(),
            binding_error(files@, operation@, invoked@, candidate@, 0)
                == binding_error(files@, operation@, invoked@, candidate@, i as int),
        decreases files.len() - i,
    {
        match bind_file_roots(&files[i], operation, invoked, candidate) {
            Ok(()) => {},
            Err(error) => { return Err(error); },
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn file_affected(file: &SourceFile, nodes: Seq<String>) -> bool {
    node_affected("file:"@, file.path@, nodes)
}

pub open spec fn node_affected(prefix: Seq<char>, value: Seq<char>, nodes: Seq<String>) -> bool {
    exists|i: int| 0 <= i < nodes.len()
        && (#[trigger] nodes[i])@ == prefix + value
}

pub(super) fn affected_node(prefix: &str, value: &str, nodes: &Vec<String>) -> (affected: bool)
    ensures affected == node_affected(prefix@, value@, nodes@),
{
    let mut name = Vec::new();
    append_bytes(&mut name, prefix.as_bytes());
    append_bytes(&mut name, value.as_bytes());
    proof {
        super::encode_concat(prefix@, value@);
        vstd::utf8::encode_utf8_decode_utf8(prefix@ + value@);
    }
    let mut i = 0;
    while i < nodes.len()
        invariant 0 <= i <= nodes.len(),
            name@ == vstd::utf8::encode_utf8(prefix@ + value@),
            forall|j: int| 0 <= j < i ==> (#[trigger] nodes[j])@ != prefix@ + value@,
        decreases nodes.len() - i,
    {
        proof {
            vstd::utf8::encode_utf8_decode_utf8(nodes[i as int]@);
            vstd::utf8::encode_utf8_decode_utf8(prefix@ + value@);
        }
        let same = equal_bytes(nodes[i].as_str().as_bytes(), name.as_slice());
        assert(same == (nodes[i as int]@ == prefix@ + value@));
        if same { return true; }
        i += 1;
    }
    false
}

/// 来自现役完整方法登记的借用字段，不从已选中方法反推影响。
pub struct SourceMethodScope<'a> {
    pub operation: &'a str,
    pub owner: &'a str,
    pub tool: &'a str,
}

pub open spec fn root_affected(
    root: &SourceProofRoot, nodes: Seq<String>, scopes: Seq<SourceMethodScope>,
) -> bool {
    node_affected("file:"@, root.path@, nodes)
        || exists|i: int| 0 <= i < scopes.len()
            && (#[trigger] scopes[i]).operation@ == root.operation@
            && (node_affected(""@, scopes[i].owner@, nodes)
                || node_affected("tool:"@, scopes[i].tool@, nodes))
}

fn affected_root(
    root: &SourceProofRoot, nodes: &Vec<String>, scopes: &Vec<SourceMethodScope>,
) -> (affected: bool)
    ensures affected == root_affected(root, nodes@, scopes@),
{
    if affected_node("file:", root.path.as_str(), nodes) { return true; }
    let mut i = 0;
    while i < scopes.len()
        invariant 0 <= i <= scopes.len(),
            !node_affected("file:"@, root.path@, nodes@),
            forall|j: int| 0 <= j < i ==> (#[trigger] scopes[j]).operation@ != root.operation@
                || (!node_affected(""@, scopes[j].owner@, nodes@)
                    && !node_affected("tool:"@, scopes[j].tool@, nodes@)),
        decreases scopes.len() - i,
    {
        if super::equal_text(scopes[i].operation, root.operation.as_str())
            && (affected_node("", scopes[i].owner, nodes)
                || affected_node("tool:", scopes[i].tool, nodes)) { return true; }
        i += 1;
    }
    false
}

pub open spec fn file_plan_affected(
    file: &SourceFile, nodes: Seq<String>, scopes: Seq<SourceMethodScope>,
) -> bool {
    file_affected(file, nodes) || match &file.verification {
        None => false,
        Some(declaration) => exists|i: int| 0 <= i < declaration.roots.len()
            && root_affected(#[trigger] &declaration.roots[i], nodes, scopes),
    }
}

fn affected_file_plan(
    file: &SourceFile, nodes: &Vec<String>, scopes: &Vec<SourceMethodScope>,
) -> (affected: bool)
    ensures affected == file_plan_affected(file, nodes@, scopes@),
{
    if affected_node("file:", file.path.as_str(), nodes) { return true; }
    let declaration = match &file.verification { None => { return false; }, Some(value) => value };
    let mut i = 0;
    while i < declaration.roots.len()
        invariant 0 <= i <= declaration.roots.len(),
            !file_affected(file, nodes@),
            file.verification.is_some(), file.verification.unwrap() == *declaration,
            forall|j: int| 0 <= j < i ==>
                !root_affected(#[trigger] &declaration.roots[j], nodes@, scopes@),
        decreases declaration.roots.len() - i,
    {
        if affected_root(&declaration.roots[i], nodes, scopes) { return true; }
        i += 1;
    }
    false
}

/// A Cargo method names each independently replayed root in the registered invocation.
pub open spec fn cargo_root_argument(args: Seq<String>, root: Seq<char>) -> bool {
    args.len() >= 3 && args[1]@ == "--cargo-verus-roots"@
        && exists|i: int| 2 <= i < args.len() && #[trigger] args[i]@ == root
}

pub fn has_cargo_root_argument(args: &Vec<String>, root: &str) -> (found: bool)
    ensures found == cargo_root_argument(args@,root@),
{
    if args.len() < 3 || !super::equal_text(args[1].as_str(),"--cargo-verus-roots") { return false; }
    let mut i = 2;
    while i < args.len()
        invariant 2 <= i <= args.len(), args.len() >= 3, args[1]@ == "--cargo-verus-roots"@,
            forall|j: int| 2 <= j < i ==> #[trigger] args[j]@ != root@,
        decreases args.len() - i,
    {
        if super::equal_text(args[i].as_str(),root) { return true; }
        i += 1;
    }
    false
}

pub open spec fn proof_root_argument(args: Seq<String>, root: Seq<char>) -> bool {
    if super::verifier_arguments(args) { args[8]@ == root }
    else { cargo_root_argument(args, root) || cross_root_argument(args, root) }
}

pub open spec fn cross_root_argument(args: Seq<String>, root: Seq<char>) -> bool {
    args.len() >= 5 && args[0]@ == "verus-cross-v1"@ && args[1]@ == "--scheduled"@
        && exists|i: int| 4 <= i < args.len() && #[trigger] args[i]@ == root
}

pub fn has_cross_root_argument(args: &Vec<String>, root: &str) -> (found: bool)
    ensures found == cross_root_argument(args@, root@),
{
    if args.len() < 5 || !super::equal_text(args[0].as_str(), "verus-cross-v1")
        || !super::equal_text(args[1].as_str(), "--scheduled")
    { return false; }
    let mut i = 4;
    while i < args.len()
        invariant 4 <= i <= args.len(), args.len() >= 5,
            args[0]@ == "verus-cross-v1"@, args[1]@ == "--scheduled"@,
            forall|j: int| 4 <= j < i ==> #[trigger] args[j]@ != root@,
        decreases args.len() - i,
    {
        if super::equal_text(args[i].as_str(), root) { return true; }
        i += 1;
    }
    false
}

/// 使用已选中计划中的真实方法；登记存在不能代替本次选择。
pub open spec fn root_planned(root: &SourceProofRoot, methods: Seq<super::ProofInvocation>) -> bool {
    exists|i: int| super::unique_proof_invocation(methods, root.operation@, i)
        && methods[i].output_contract.is_some()
        && super::valid_contract(methods[i].output_contract)
        && proof_root_argument(methods[i].argv@,root.path@)
}

fn planned_root(root: &SourceProofRoot, methods: &Vec<super::ProofInvocation>) -> (planned: bool)
    ensures planned == root_planned(root, methods@),
{
    let index = match super::find_proof_invocation(methods, root.operation.as_str()) {
        Ok(index) => index,
        Err(_) => { return false; },
    };
    proof {
        if root_planned(root, methods@) {
            let witness = choose|i: int| super::unique_proof_invocation(methods@, root.operation@, i)
                && methods[i].output_contract.is_some()
                && super::valid_contract(methods[i].output_contract)
                && proof_root_argument(methods[i].argv@,root.path@);
            assert(witness == index as int);
        }
    }
    let method = &methods[index];
    if method.output_contract.is_none() || super::validate_contract(method.output_contract).is_err() { return false; }
    if super::canonical_verifier_arguments(method.argv) {
        super::equal_text(method.argv[8].as_str(), root.path.as_str())
    } else {
        has_cargo_root_argument(method.argv, root.path.as_str())
            || has_cross_root_argument(method.argv, root.path.as_str())
    }
}

pub open spec fn path_suffix(text: Seq<u8>, suffix: Seq<u8>) -> bool {
    text.len() >= suffix.len() && prefix_at(text, text.len() - suffix.len(), suffix)
}

fn has_path_suffix(text: &str, suffix: &str) -> (matched: bool)
    ensures matched == path_suffix(vstd::utf8::encode_utf8(text@), vstd::utf8::encode_utf8(suffix@)),
{
    let value = text.as_bytes();
    let end = suffix.as_bytes();
    value.len() >= end.len() && matches_at(value, value.len() - end.len(), end)
}

/// Only dependency entries may be supplied from a host's existing Lean package.
pub fn reuse_lean_dependency(private_entry_exists: bool, selected_module_artifact: bool) -> (reuse: bool)
    ensures reuse == (!private_entry_exists && !selected_module_artifact),
{
    !private_entry_exists && !selected_module_artifact
}

pub open spec fn native_arguments(args: Seq<String>, file: Seq<char>, consumer: Seq<char>) -> bool {
    args.len() >= 4 && args[0]@ == "native-source-v1"@
        && args[2]@ == file && args[3]@ == consumer && file != consumer
        && (((args.len() == 4 && args[1]@ == "python-unittest"@
                || args.len() == 5 && args[1]@ == "python-case"@ && args[4]@.len() > 0)
                && path_suffix(vstd::utf8::encode_utf8(file), vstd::utf8::encode_utf8(".py"@))
                && path_suffix(vstd::utf8::encode_utf8(consumer), vstd::utf8::encode_utf8(".py"@)))
            || (args.len() == 4 && args[1]@ == "lean-check"@
                && path_suffix(vstd::utf8::encode_utf8(file), vstd::utf8::encode_utf8(".lean"@))
                && (path_suffix(vstd::utf8::encode_utf8(consumer), vstd::utf8::encode_utf8(".json"@))
                    || path_suffix(vstd::utf8::encode_utf8(consumer), vstd::utf8::encode_utf8(".lean"@))))
            || (args.len() == 5 && args[1]@ == "lake-config"@ && args[4]@.len() > 0
                && (file == "lakefile.lean"@ || path_suffix(vstd::utf8::encode_utf8(file), vstd::utf8::encode_utf8("/lakefile.lean"@)))
                && path_suffix(vstd::utf8::encode_utf8(consumer), vstd::utf8::encode_utf8(".lean"@)))
            || (args.len() == 6 && args[1]@ == "lean-import"@ && args[4]@.len() > 0 && args[5]@.len() > 0 && args[4]@ != args[5]@
                && path_suffix(vstd::utf8::encode_utf8(file), vstd::utf8::encode_utf8(".lean"@))
                && path_suffix(vstd::utf8::encode_utf8(consumer), vstd::utf8::encode_utf8(".lean"@))))
}

pub fn valid_native_arguments(args: &Vec<String>, file: &str, consumer: &str) -> (valid: bool)
    ensures valid == native_arguments(args@, file@, consumer@),
{
    args.len() >= 4 && super::equal_text(args[0].as_str(), "native-source-v1")
        && super::equal_text(args[2].as_str(), file) && super::equal_text(args[3].as_str(), consumer)
        && !super::equal_text(file, consumer)
        && (((args.len() == 4 && super::equal_text(args[1].as_str(), "python-unittest")
                || args.len() == 5 && super::equal_text(args[1].as_str(), "python-case") && !args[4].as_str().is_empty())
                && has_path_suffix(file, ".py") && has_path_suffix(consumer, ".py"))
            || (args.len() == 4 && super::equal_text(args[1].as_str(), "lean-check")
                && has_path_suffix(file, ".lean") && (has_path_suffix(consumer, ".json") || has_path_suffix(consumer, ".lean")))
            || (args.len() == 5 && super::equal_text(args[1].as_str(), "lake-config") && !args[4].as_str().is_empty()
                && (super::equal_text(file, "lakefile.lean") || has_path_suffix(file, "/lakefile.lean")) && has_path_suffix(consumer, ".lean"))
            || (args.len() == 6 && super::equal_text(args[1].as_str(), "lean-import")
                && !args[4].as_str().is_empty() && !args[5].as_str().is_empty() && !super::equal_text(args[4].as_str(),args[5].as_str())
                && has_path_suffix(file, ".lean") && has_path_suffix(consumer, ".lean")))
}

pub fn direct_lean_import(paths: &Vec<String>, object: &str) -> (found: bool)
    ensures found == (object@.len() > 0 &&
        exists|i: int| 0 <= i < paths.len() && (#[trigger] paths[i])@ == object@),
{
    if object.is_empty() { return false; }
    let mut i = 0usize;
    while i < paths.len()
        invariant i <= paths.len(), object@.len() > 0,
            forall|k: int| 0 <= k < i ==> (#[trigger] paths[k])@ != object@,
        decreases paths.len() - i,
    {
        if super::equal_text(paths[i].as_str(), object) { return true; }
        i += 1;
    }
    false
}

pub open spec fn native_owner(scopes: Seq<SourceMethodScope>, op: Seq<char>, i: int, found: bool) -> bool
    decreases scopes.len() - i,
{
    if i < 0 || i >= scopes.len() { found }
    else if scopes[i].operation@ != op { native_owner(scopes,op,i+1,found) }
    else { !found && scopes[i].tool@ == "chrono-harness"@ && scopes[i].owner@.len() > 0
        && native_owner(scopes,op,i+1,true) }
}

fn unique_native_owner(scopes: &Vec<SourceMethodScope>, operation: &str) -> (valid: bool)
    ensures valid == native_owner(scopes@,operation@,0,false),
{
    let mut found = false;
    let mut i = 0usize;
    while i < scopes.len()
        invariant i <= scopes.len(),
            native_owner(scopes@,operation@,0,false) == native_owner(scopes@,operation@,i as int,found),
        decreases scopes.len() - i,
    {
        reveal_with_fuel(native_owner,2);
        let scope = &scopes[i];
        if super::equal_text(scope.operation, operation) {
            if found || !super::equal_text(scope.tool,"chrono-harness") || scope.owner.is_empty() { return false; }
            found = true;
        }
        i += 1;
    }
    found
}

pub open spec fn native_root_planned(file: Seq<char>, root: &SourceProofRoot, is_test: bool,
    methods: Seq<super::ProofInvocation>, scopes: Seq<SourceMethodScope>) -> bool {
    native_owner(scopes,root.operation@,0,false) && exists|i: int|
        super::unique_proof_invocation(methods,root.operation@,i)
        && methods[i].output_contract.is_none() && native_arguments(methods[i].argv@,
            if is_test { root.path@ } else { file }, if is_test { file } else { root.path@ })
}

fn planned_native_root(file: &str, root: &SourceProofRoot, is_test: bool, methods: &Vec<super::ProofInvocation>,
    scopes: &Vec<SourceMethodScope>) -> (valid: bool)
    ensures valid == native_root_planned(file@,root,is_test,methods@,scopes@),
{
    if !unique_native_owner(scopes,root.operation.as_str()) { return false; }
    let i = match super::find_proof_invocation(methods,root.operation.as_str()) {
        Ok(index) => index, Err(_) => { return false; },
    };
    let (source, consumer) = if is_test { (root.path.as_str(), file) } else { (file, root.path.as_str()) };
    proof {
        if native_root_planned(file@,root,is_test,methods@,scopes@) {
            let j = choose|j:int| super::unique_proof_invocation(methods@,root.operation@,j)
                && methods@[j].output_contract.is_none()
                && native_arguments(methods@[j].argv@,source@,consumer@);
            assert(j == i as int);
        }
    }
    methods[i].output_contract.is_none() && valid_native_arguments(methods[i].argv,source,consumer)
}

pub open spec fn file_plan_error(
    file: &SourceFile, nodes: Seq<String>, methods: Seq<super::ProofInvocation>,
    scopes: Seq<SourceMethodScope>, require_classification: bool, evidence: &continuity::Continuity, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases match &file.verification { Some(value) => value.roots.len() - index, None => 0int },
{
    if !file_plan_affected(file, nodes, scopes) { None }
    else if file.verification.is_none() {
        if require_classification && !evidence.preserves(file.path@) {
            Some(("E_VERUS_COVERAGE: affected file lacks explicit verification classification: "@, file.path@))
        } else { None }
    } else if !source_declaration_valid(file) {
        Some(("E_VERUS_COVERAGE: invalid affected file proof declaration: "@, file.path@))
    } else {
        let declaration = file.verification.unwrap();
        if index < 0 || index >= declaration.roots.len() { None }
        else if (file_affected(file, nodes) || root_affected(&declaration.roots[index], nodes, scopes))
            && !(if matches!(declaration.role, SourceRole::NativeProgram | SourceRole::NativeTest) {
                native_root_planned(file.path@,&declaration.roots[index],matches!(declaration.role, SourceRole::NativeTest),methods,scopes)
            } else { root_planned(&declaration.roots[index], methods) }) {
            if matches!(declaration.role, SourceRole::NativeProgram | SourceRole::NativeTest) {
                Some(("E_NATIVE_SOURCE: declared source lacks a selected native check: "@, file.path@))
            } else {
                Some(("E_VERUS_COVERAGE: declared root lacks a unique strict Verus invocation in the selected plan: "@, file.path@))
            }
        } else { file_plan_error(file, nodes, methods, scopes, require_classification, evidence, index + 1) }
    }
}

fn validate_file_plan<'a>(
    file: &'a SourceFile, nodes: &Vec<String>, methods: &Vec<super::ProofInvocation>,
    scopes: &Vec<SourceMethodScope>, require_classification: bool, evidence: &continuity::Continuity,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => file_plan_error(file, nodes@, methods@, scopes@, require_classification, evidence, 0).is_none(),
        Err(error) => file_plan_error(file, nodes@, methods@, scopes@, require_classification, evidence, 0) == Some(error.view()),
    },
{
    reveal_with_fuel(file_plan_error, 2);
    if !affected_file_plan(file, nodes, scopes) { return Ok(()); }
    let declaration = match &file.verification {
        None => {
            if !require_classification || evidence.preserved(file.path.as_str()) { return Ok(()); }
            return Err(CoverageError {
                message: "E_VERUS_COVERAGE: affected file lacks explicit verification classification: ",
                path: file.path.as_str(),
            });
        },
        Some(value) => value,
    };
    if !valid_source_declaration(file) {
        return Err(CoverageError { message: "E_VERUS_COVERAGE: invalid affected file proof declaration: ",
            path: file.path.as_str() });
    }
    let mut i = 0;
    while i < declaration.roots.len()
        invariant 0 <= i <= declaration.roots.len(),
            file_plan_affected(file, nodes@, scopes@), source_declaration_valid(file),
            file.verification.is_some(), file.verification.unwrap() == *declaration,
            file_plan_error(file, nodes@, methods@, scopes@, require_classification, evidence, 0)
                == file_plan_error(file, nodes@, methods@, scopes@, require_classification, evidence, i as int),
        decreases declaration.roots.len() - i,
    {
        if (affected_node("file:", file.path.as_str(), nodes)
            || affected_root(&declaration.roots[i], nodes, scopes))
        {
            if matches!(declaration.role,SourceRole::NativeProgram | SourceRole::NativeTest) {
                if !planned_native_root(file.path.as_str(),&declaration.roots[i],matches!(declaration.role,SourceRole::NativeTest),methods,scopes) {
                    return Err(CoverageError { message: "E_NATIVE_SOURCE: declared source lacks a selected native check: ",
                        path: file.path.as_str() });
                }
            } else if !planned_root(&declaration.roots[i], methods) {
                return Err(CoverageError { message: "E_VERUS_COVERAGE: declared root lacks a unique strict Verus invocation in the selected plan: ",
                    path: file.path.as_str() });
            }
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn selected_plan_error(
    files: Seq<SourceFile>, nodes: Seq<String>, methods: Seq<super::ProofInvocation>,
    scopes: Seq<SourceMethodScope>, require_classification: bool, evidence: &continuity::Continuity, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases files.len() - index,
{
    if index < 0 || index >= files.len() { None }
    else {
        match file_plan_error(&files[index], nodes, methods, scopes, require_classification, evidence, 0) {
            Some(error) => Some(error),
            None => selected_plan_error(files, nodes, methods, scopes, require_classification, evidence, index + 1),
        }
    }
}

/// 全局计划在单元拆分前核对每个受影响文件的声明根。
/// 宿主启用分类要求后，受影响文件必须显式分类；已有证明声明始终按计划核验。
pub fn validate_selected_roots<'a>(
    inventory: &'a SourceFiles, nodes: &Vec<String>, methods: &Vec<super::ProofInvocation>,
    scopes: &Vec<SourceMethodScope>, evidence: &continuity::Continuity,
) -> (out: Result<(), CoverageError<'a>>)
    ensures match out {
        Ok(()) => selected_plan_error(inventory.entries@, nodes@, methods@, scopes@,
            matches!(inventory.require_new_file_classification, Some(true)), evidence, 0).is_none(),
        Err(error) => selected_plan_error(inventory.entries@, nodes@, methods@, scopes@,
            matches!(inventory.require_new_file_classification, Some(true)), evidence, 0) == Some(error.view()),
    },
{
    let files = &inventory.entries;
    let require_classification = matches!(inventory.require_new_file_classification, Some(true));
    let mut i = 0;
    while i < files.len()
        invariant 0 <= i <= files.len(),
            files@ == inventory.entries@,
            require_classification == matches!(inventory.require_new_file_classification, Some(true)),
            selected_plan_error(files@, nodes@, methods@, scopes@, require_classification, evidence, 0)
                == selected_plan_error(files@, nodes@, methods@, scopes@, require_classification, evidence, i as int),
        decreases files.len() - i,
    {
        reveal_with_fuel(selected_plan_error, 2);
        match validate_file_plan(&files[i], nodes, methods, scopes, require_classification, evidence) {
            Ok(()) => {},
            Err(error) => { return Err(error); },
        }
        i += 1;
    }
    Ok(())
}

pub fn process_arguments(argv: &Vec<String>) -> (args: Result<Vec<String>, String>)
    ensures args.is_ok() == (argv.len() > 0),
        args.is_ok() ==> args.unwrap()@ == argv@.skip(1),
{
    if argv.len() == 0 {
        return Err("E_VERUS_SOURCES: original process argv is empty".to_string());
    }
    let mut args = Vec::new();
    let mut i = 1;
    while i < argv.len()
        invariant 1 <= i <= argv.len(), args@ == argv@.subrange(1, i as int),
        decreases argv.len() - i,
    {
        args.push(argv[i].clone());
        assert(argv@.subrange(1, i + 1) =~= argv@.subrange(1, i as int).push(argv[i as int]));
        i += 1;
    }
    Ok(args)
}

pub open spec fn source_pair_matches(source: &SourceBinding, candidate: &SourceBinding) -> bool {
    relative_components(source.path@).is_some()
        && candidate.path@ == joined_components(relative_components(source.path@).unwrap())
        && super::identifiers::digest_format(candidate.sha256@)
        && source.sha256@ == candidate.sha256@
        && source.length == candidate.length
}

pub fn matches_source_pair(source: &SourceBinding, candidate: &SourceBinding) -> (matched: bool)
    ensures matched <==> source_pair_matches(source, candidate),
{
    let Some(path) = normalize_relative_path(source.path.as_slice()) else { return false; };
    equal_bytes(path.as_slice(), candidate.path.as_slice())
        && super::identifiers::valid_digest(candidate.sha256.as_slice())
        && equal_bytes(source.sha256.as_slice(), candidate.sha256.as_slice())
        && source.length == candidate.length
}

pub open spec fn listed_source_path(sources: Seq<SourceBinding>, path: Seq<u8>, limit: int) -> bool {
    exists|i: int| 0 <= i < limit && (#[trigger] sources[i]).path@ == path
}

pub fn contains_source_path(sources: &Vec<SourceBinding>, path: &[u8], limit: usize) -> (found: bool)
    requires limit <= sources.len(),
    ensures found <==> listed_source_path(sources@, path@, limit as int),
{
    let mut i = 0;
    while i < limit
        invariant 0 <= i <= limit <= sources.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] sources[j]).path@ != path@,
        decreases limit - i,
    {
        if equal_bytes(sources[i].path.as_slice(), path) { return true; }
        i += 1;
    }
    false
}

pub open spec fn source_aliases_consistent(sources: Seq<SourceBinding>, index: int) -> bool {
    forall|j: int| 0 <= j < index && (#[trigger] sources[j]).path@ == sources[index].path@
        ==> sources[j].sha256@ == sources[index].sha256@
            && sources[j].length == sources[index].length
}

pub fn consistent_source_aliases(sources: &Vec<SourceBinding>, index: usize) -> (consistent: bool)
    requires index < sources.len(),
    ensures consistent <==> source_aliases_consistent(sources@, index as int),
{
    let mut j = 0;
    while j < index
        invariant 0 <= j <= index < sources.len(),
            forall|k: int| 0 <= k < j && (#[trigger] sources[k]).path@ == sources[index as int].path@
                ==> sources[k].sha256@ == sources[index as int].sha256@
                    && sources[k].length == sources[index as int].length,
        decreases index - j,
    {
        if equal_bytes(sources[j].path.as_slice(), sources[index].path.as_slice())
            && (!equal_bytes(sources[j].sha256.as_slice(), sources[index].sha256.as_slice())
                || sources[j].length != sources[index].length) { return false; }
        j += 1;
    }
    true
}

pub open spec fn source_metadata_admitted(
    sources: Seq<SourceBinding>, candidate: Seq<SourceBinding>, root: Seq<u8>,
) -> bool {
    sources.len() > 0 && sources.len() == candidate.len()
        && (forall|i: int| 0 <= i < sources.len() ==>
            source_pair_matches(#[trigger] &sources[i], &candidate[i]))
        && (forall|i: int| 0 <= i < candidate.len() ==>
            #[trigger] source_aliases_consistent(candidate, i))
        && listed_source_path(candidate, root, candidate.len() as int)
}

/// 每个原编译器路径逐项对应候选条目，同一规范路径的别名须有相同摘要和长度；
/// 完整根路径必须出现。调用方须从固定登记／Git 取得预期条目。
pub fn admit_source_metadata(
    sources: &Vec<SourceBinding>, candidate: &Vec<SourceBinding>, root: &[u8],
) -> (accepted: bool)
    ensures accepted <==> source_metadata_admitted(sources@, candidate@, root@),
{
    if sources.len() == 0 || sources.len() != candidate.len() { return false; }
    let mut i = 0;
    while i < sources.len()
        invariant 0 <= i <= sources.len(), 0 < sources.len() == candidate.len(),
            forall|j: int| 0 <= j < i ==>
                source_pair_matches(#[trigger] &sources[j], &candidate[j]),
            forall|j: int| 0 <= j < i ==>
                #[trigger] source_aliases_consistent(candidate@, j),
        decreases sources.len() - i,
    {
        if !matches_source_pair(&sources[i], &candidate[i]) { return false; }
        if !consistent_source_aliases(candidate, i) { return false; }
        i += 1;
    }
    contains_source_path(candidate, root, candidate.len())
}

pub open spec fn checksum_prefix(source: &SourceBinding) -> Seq<u8> {
    vstd::utf8::encode_utf8("# checksum:sha256="@) + source.sha256@ + vstd::utf8::encode_utf8(" file_len:"@)
}

pub open spec fn checksum_line(source: &SourceBinding) -> Seq<u8> {
    checksum_prefix(source) + decimal_text(source.length as nat)
        + seq![32u8] + dependency_escape(source.path@)
}

pub fn matches_checksum(line: &[u8], source: &SourceBinding) -> (matched: bool)
    ensures matched <==> line@ == checksum_line(source),
{
    let mut prefix = Vec::new();
    append_bytes(&mut prefix, "# checksum:sha256=".as_bytes());
    append_bytes(&mut prefix, source.sha256.as_slice());
    append_bytes(&mut prefix, " file_len:".as_bytes());
    let length = decimal_bytes(source.length);
    append_bytes(&mut prefix, length.as_slice());
    prefix.push(32u8);
    assert(prefix@ =~= checksum_prefix(source) + decimal_text(source.length as nat) + seq![32u8]);
    let path = encode_path(source.path.as_slice());
    append_bytes(&mut prefix, path.as_slice());
    assert(prefix@ =~= checksum_line(source));
    equal_bytes(line, prefix.as_slice())
}

pub open spec fn source_paths(sources: Seq<SourceBinding>) -> Seq<Seq<u8>> {
    sources.map(|i: int, source: SourceBinding| source.path@)
}

pub open spec fn phony_rules(sources: Seq<SourceBinding>) -> Seq<u8>
    decreases sources.len(),
{
    if sources.len() == 0 { Seq::empty() }
    else { phony_rules(sources.drop_last()) + dependency_escape(sources.last().path@) + seq![58u8, 10u8] }
}

/// rustc either separates all target rules with a blank line, or writes them consecutively.
pub open spec fn spaced_target_rules(input: Seq<u8>) -> bool {
    let end = next_byte(input, 0, 10u8);
    end + 1 < input.len() && input[end + 1] == 10u8
}

fn has_spaced_target_rules(input: &[u8]) -> (spaced: bool)
    ensures spaced == spaced_target_rules(input@),
{
    let end = find_byte(input, 0, 10u8);
    end < input.len() && end + 1 < input.len() && input[end + 1] == 10u8
}

pub open spec fn target_ending(spaced: bool) -> Seq<u8> {
    if spaced { seq![10u8, 10u8] } else { seq![10u8] }
}

fn append_target_ending(header: &mut Vec<u8>, spaced: bool)
    ensures final(header)@ == old(header)@ + target_ending(spaced),
{
    if spaced { append_bytes(header, &[10u8, 10u8]); }
    else { append_bytes(header, &[10u8]); }
}

pub open spec fn dependency_header(output: Seq<u8>, sources: Seq<SourceBinding>, spaced: bool) -> Seq<u8> {
    target_prefix(output) + dependency_encoding(source_paths(sources)) + target_ending(spaced)
        + output + seq![58u8, 32u8] + dependency_encoding(source_paths(sources)) + target_ending(spaced)
        + phony_rules(sources)
}

pub fn dependency_header_bytes(output: &[u8], sources: &Vec<SourceBinding>, spaced: bool) -> (header: Vec<u8>)
    ensures header@ == dependency_header(output@, sources@, spaced),
{
    let mut list = Vec::new();
    let mut i = 0;
    assert(source_paths(sources@.take(0)) =~= Seq::<Seq<u8>>::empty());
    while i < sources.len()
        invariant 0 <= i <= sources.len(),
            list@ == dependency_encoding(source_paths(sources@.take(i as int))),
        decreases sources.len() - i,
    {
        let ghost previous = source_paths(sources@.take(i as int));
        let path = encode_path(sources[i].path.as_slice());
        if i > 0 { list.push(32u8); }
        append_bytes(&mut list, path.as_slice());
        assert(source_paths(sources@.take(i + 1)) =~= previous.push(sources@[i as int].path@));
        assert(previous.push(sources@[i as int].path@).drop_last() =~= previous);
        i += 1;
    }
    assert(sources@.take(i as int) =~= sources@);
    let mut header = Vec::new();
    append_bytes(&mut header, output);
    append_bytes(&mut header, &[46u8, 100u8, 58u8, 32u8]);
    append_bytes(&mut header, list.as_slice());
    append_target_ending(&mut header, spaced);
    append_bytes(&mut header, output);
    append_bytes(&mut header, &[58u8, 32u8]);
    append_bytes(&mut header, list.as_slice());
    append_target_ending(&mut header, spaced);
    let ghost targets = header@;
    assert(phony_rules(sources@.take(0)) == Seq::<u8>::empty());
    i = 0;
    while i < sources.len()
        invariant 0 <= i <= sources.len(), header@ == targets + phony_rules(sources@.take(i as int)),
        decreases sources.len() - i,
    {
        let path = encode_path(sources[i].path.as_slice());
        append_bytes(&mut header, path.as_slice());
        append_bytes(&mut header, &[58u8, 10u8]);
        assert(sources@.take(i + 1).drop_last() =~= sources@.take(i as int));
        i += 1;
    }
    assert(sources@.take(i as int) =~= sources@);
    header
}

pub open spec fn checksum_trailer(
    input: Seq<u8>, sources: Seq<SourceBinding>, index: int, before_checksums: bool,
) -> bool
    recommends 0 <= index <= sources.len(),
    decreases input.len(),
{
    if input.len() == 0 { index == sources.len() }
    else {
        let end = next_byte(input, 0, 10u8);
        if end < 0 || end >= input.len() { false }
        else {
            let line = input.take(end);
            let remaining = input.skip(end + 1);
            if index < sources.len() {
                if before_checksums && (line.len() == 0
                    || prefix_at(line, 0, vstd::utf8::encode_utf8("# env-dep:"@))) {
                    checksum_trailer(remaining, sources, index, true)
                } else {
                    line == checksum_line(&sources[index])
                        && checksum_trailer(remaining, sources, index + 1, false)
                }
            } else {
                line.len() == 0 && checksum_trailer(remaining, sources, index, false)
            }
        }
    }
}

pub open spec fn proof_roots_use_registered_operations(
    file: &SourceFile, operations: Seq<String>,
) -> bool {
    match &file.verification {
        None => true,
        Some(declaration) => match &declaration.role {
            SourceRole::Data => declaration.roots.len() == 0,
            SourceRole::Program | SourceRole::NativeProgram | SourceRole::NativeTest | SourceRole::Specification =>
                forall|i: int| 0 <= i < declaration.roots.len() ==>
                    proof_root_operation_registered(
                        #[trigger] &declaration.roots[i], operations),
        },
    }
}

/// 单个声明根必须指向现役 execution plan 的真实操作。
/// The public declaration query reports the first failing file in input order.
pub open spec fn first_declaration_error(
    files: Seq<SourceFile>, operations: Seq<String>, index: int,
) -> Option<(Seq<char>, Seq<char>)>
    decreases files.len() - index,
{
    if index < 0 || index >= files.len() { None }
    else if !source_declaration_valid(&files[index]) {
        Some((files[index].path@, "E_VERUS_COVERAGE: invalid file proof declaration"@))
    } else if !proof_roots_use_registered_operations(&files[index], operations) {
        Some((files[index].path@, "E_VERUS_COVERAGE: proof root operation is not registered"@))
    } else { first_declaration_error(files, operations, index + 1) }
}

pub fn source_declarations<'a>(
    files: &'a Vec<SourceFile>, operations: &Vec<String>, reference_paths: &Vec<String>,
) -> (result: Result<Vec<bool>, (&'a str, String)>)
    ensures match result {
        Err((path, message)) => first_declaration_error(files@, operations@, 0)
            == Some((path@, message@)),
        Ok(valid) => first_declaration_error(files@, operations@, 0).is_none()
            && valid@.len() == reference_paths@.len()
            && forall|i: int| 0 <= i < valid@.len() ==> valid@[i] ==
                canonical_source_path(vstd::utf8::encode_utf8(reference_paths@[i]@)),
    },
{
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), first_declaration_error(files@, operations@, 0)
            == first_declaration_error(files@, operations@, i as int),
        decreases files.len() - i,
    {
        let file = &files[i];
        if let Err(message) = validate_source_declaration(file) {
            return Err((file.path.as_str(), message));
        }
        if !proof_roots_have_registered_operations(file, operations) {
            return Err((file.path.as_str(), "E_VERUS_COVERAGE: proof root operation is not registered".to_string()));
        }
        i += 1;
    }
    let mut valid = Vec::new();
    while valid.len() < reference_paths.len()
        invariant valid.len() <= reference_paths.len(),
            forall|j: int| 0 <= j < valid@.len() ==> valid@[j] ==
                canonical_source_path(vstd::utf8::encode_utf8(reference_paths@[j]@)),
        decreases reference_paths.len() - valid.len(),
    {
        let next = canonical_source_name(reference_paths[valid.len()].as_str());
        valid.push(next);
    }
    Ok(valid)
}

pub open spec fn proof_root_operation_registered(
    root: &SourceProofRoot, operations: Seq<String>,
) -> bool {
    exists|j: int| 0 <= j < operations.len()
        && operations[j]@ == root.operation@
}

fn operation_is_registered(
    root: &SourceProofRoot, operations: &Vec<String>,
) -> (valid: bool)
    ensures valid == proof_root_operation_registered(root, operations@),
{
    let target = &root.operation;
    let mut j = 0;
    let mut found = false;
    while j < operations.len()
        invariant 0 <= j <= operations.len(), !found ==>
                forall|k: int| 0 <= k < j ==> operations[k]@ != target@,
            found <==> exists|k: int| 0 <= k < j && operations[k]@ == target@,
        decreases operations.len() - j,
    {
        if super::equal_text(operations[j].as_str(), target.as_str()) {
            found = true;
        }
        j += 1;
    }
    assert(found == proof_root_operation_registered(root, operations@));
    found
}

/// 每个已声明程序／规格根必须指向现役 execution plan 的真实操作。
pub fn proof_roots_have_registered_operations(
    file: &SourceFile, operations: &Vec<String>,
) -> (valid: bool)
    ensures valid == proof_roots_use_registered_operations(file, operations@),
{
    let declaration = match &file.verification {
        None => { return true; },
        Some(value) => value,
    };
    match &declaration.role {
        SourceRole::Data => { return declaration.roots.len() == 0; },
        SourceRole::Program | SourceRole::NativeProgram | SourceRole::NativeTest | SourceRole::Specification => {},
    }
    let mut i = 0;
    let mut valid = true;
    while i < declaration.roots.len()
        invariant 0 <= i <= declaration.roots.len(),
            valid == (forall|k: int| 0 <= k < i as int ==>
                proof_root_operation_registered(
                    #[trigger] &declaration.roots[k], operations@)),
        decreases declaration.roots.len() - i,
    {
        let current = operation_is_registered(&declaration.roots[i], operations);
        valid = valid && current;
        i += 1;
    }
    assert(i == declaration.roots.len());
    assert(valid == (forall|k: int| 0 <= k < declaration.roots.len() as int ==>
        proof_root_operation_registered(#[trigger] &declaration.roots[k], operations@)));
    assert(valid == proof_roots_use_registered_operations(file, operations@));
    valid
}

pub open spec fn dependency_content_matches(
    input: Seq<u8>, output: Seq<u8>, sources: Seq<SourceBinding>,
) -> bool {
    let header = dependency_header(output, sources, spaced_target_rules(input));
    sources.len() > 0 && prefix_at(input, 0, header)
        && checksum_trailer(input.skip(header.len() as int), sources, 0, true)
}

pub open spec fn cargo_target_rules(targets: Seq<Vec<u8>>, sources: Seq<SourceBinding>, spaced: bool) -> Seq<u8>
    decreases targets.len(),
{
    if targets.len() == 0 { Seq::empty() }
    else { cargo_target_rules(targets.drop_last(), sources, spaced)
        + dependency_escape(targets.last()@) + seq![58u8, 32u8]
        + dependency_encoding(source_paths(sources)) + target_ending(spaced) }
}

/// Cargo 编译器记录可以有多个明确目标，源码和二进制输入仍逐项核对。
pub fn cargo_header_bytes(targets: &Vec<Vec<u8>>, sources: &Vec<SourceBinding>, spaced: bool) -> (header: Vec<u8>)
    ensures header@ == cargo_target_rules(targets@, sources@, spaced) + phony_rules(sources@),
{
    let mut list = Vec::new();
    let mut i = 0;
    assert(source_paths(sources@.take(0)) =~= Seq::<Seq<u8>>::empty());
    while i < sources.len()
        invariant 0 <= i <= sources.len(),
            list@ == dependency_encoding(source_paths(sources@.take(i as int))),
        decreases sources.len() - i,
    {
        let ghost previous = source_paths(sources@.take(i as int));
        let path = encode_path(sources[i].path.as_slice());
        if i > 0 { list.push(32u8); }
        append_bytes(&mut list, path.as_slice());
        assert(source_paths(sources@.take(i + 1)) =~= previous.push(sources@[i as int].path@));
        assert(previous.push(sources@[i as int].path@).drop_last() =~= previous);
        i += 1;
    }
    assert(sources@.take(i as int) =~= sources@);
    let mut header = Vec::new();
    i = 0;
    while i < targets.len()
        invariant 0 <= i <= targets.len(),
            header@ == cargo_target_rules(targets@.take(i as int), sources@, spaced),
            list@ == dependency_encoding(source_paths(sources@)),
        decreases targets.len() - i,
    {
        let target = encode_path(targets[i].as_slice());
        append_bytes(&mut header, target.as_slice());
        append_bytes(&mut header, &[58u8, 32u8]);
        append_bytes(&mut header, list.as_slice());
        append_target_ending(&mut header, spaced);
        assert(targets@.take(i + 1).drop_last() =~= targets@.take(i as int));
        i += 1;
    }
    assert(targets@.take(i as int) =~= targets@);
    let ghost rules = header@;
    assert(phony_rules(sources@.take(0)) == Seq::<u8>::empty());
    i = 0;
    while i < sources.len()
        invariant 0 <= i <= sources.len(),
            header@ == rules + phony_rules(sources@.take(i as int)),
        decreases sources.len() - i,
    {
        let path = encode_path(sources[i].path.as_slice());
        append_bytes(&mut header, path.as_slice());
        append_bytes(&mut header, &[58u8, 10u8]);
        assert(sources@.take(i + 1).drop_last() =~= sources@.take(i as int));
        i += 1;
    }
    assert(sources@.take(i as int) =~= sources@);
    header
}

pub open spec fn cargo_dependency_matches(
    input: Seq<u8>, targets: Seq<Vec<u8>>, sources: Seq<SourceBinding>,
) -> bool {
    let header = cargo_target_rules(targets, sources, spaced_target_rules(input)) + phony_rules(sources);
    targets.len() > 0 && sources.len() > 0 && prefix_at(input, 0, header)
        && checksum_trailer(input.skip(header.len() as int), sources, 0, true)
}

pub fn matches_cargo_dependency(
    input: &[u8], targets: &Vec<Vec<u8>>, sources: &Vec<SourceBinding>,
) -> (matched: bool)
    ensures matched <==> cargo_dependency_matches(input@, targets@, sources@),
{
    if targets.len() == 0 || sources.len() == 0 { return false; }
    let header = cargo_header_bytes(targets, sources, has_spaced_target_rules(input));
    if !matches_at(input, 0, header.as_slice()) { return false; }
    matches_checksum_suffix(input, header.len(), sources)
}

/// 按预期源码元数据精确核对完整有序内容；调用方仍须把每个预期路径、摘要和
/// 长度绑定到固定源码字节，单独通过此函数不建立该来源关系。
pub fn matches_dependency_content(input: &[u8], output: &[u8], sources: &Vec<SourceBinding>) -> (matched: bool)
    ensures matched <==> dependency_content_matches(input@, output@, sources@),
{
    if sources.len() == 0 { return false; }
    let header = dependency_header_bytes(output, sources, has_spaced_target_rules(input));
    if !matches_at(input, 0, header.as_slice()) { return false; }
    matches_checksum_suffix(input, header.len(), sources)
}

/// 两种当前编译入口共用同一完整 checksum 尾部，不扫描成功子串。
pub fn matches_checksum_suffix(input: &[u8], start: usize, sources: &Vec<SourceBinding>) -> (matched: bool)
    requires start <= input.len(), sources.len() > 0,
    ensures matched <==> checksum_trailer(input@.skip(start as int), sources@, 0, true),
{
    let mut position = start;
    let mut index = 0;
    let mut before_checksums = true;
    while position < input.len()
        invariant
            start <= position <= input.len(), 0 <= index <= sources.len(),
            sources.len() > 0,
            checksum_trailer(input@.skip(start as int), sources@, 0, true)
                == checksum_trailer(input@.skip(position as int), sources@, index as int, before_checksums),
        decreases input.len() - position,
    {
        let end = find_byte(input, position, 10u8);
        proof { next_byte_shift(input@, position as int, 10u8); }
        if end == input.len() {
            assert(!checksum_trailer(input@.skip(position as int), sources@, index as int, before_checksums));
            return false;
        }
        let line = copy_range(input, position, end);
        assert(line@ =~= input@.skip(position as int).take(end - position));
        assert(input@.skip(end + 1) =~= input@.skip(position as int).skip(end - position + 1));
        if index < sources.len() {
            if before_checksums && (line.len() == 0
                || matches_at(line.as_slice(), 0, "# env-dep:".as_bytes())) {
            } else {
                if !matches_checksum(line.as_slice(), &sources[index]) {
                    assert(!checksum_trailer(input@.skip(position as int), sources@, index as int, before_checksums));
                    return false;
                }
                index += 1;
                before_checksums = false;
            }
        } else {
            if line.len() != 0 { return false; }
            before_checksums = false;
        }
        position = end + 1;
    }
    assert(input@.skip(position as int) =~= Seq::<u8>::empty());
    index == sources.len()
}

pub proof fn next_byte_shift(input: Seq<u8>, start: int, byte: u8)
    requires 0 <= start <= input.len(),
    ensures next_byte(input.skip(start), 0, byte) == next_byte(input, start, byte) - start,
    decreases input.len() - start,
{
    next_byte_suffix(input, start, 0, byte);
}

proof fn next_byte_suffix(input: Seq<u8>, start: int, offset: int, byte: u8)
    requires 0 <= start <= input.len(), 0 <= offset <= input.len() - start,
    ensures next_byte(input.skip(start), offset, byte) == next_byte(input, start + offset, byte) - start,
    decreases input.len() - start - offset,
{
    if start + offset < input.len() && input[start + offset] != byte {
        next_byte_suffix(input, start, offset + 1, byte);
    }
}

pub proof fn next_byte_at(input: Seq<u8>, start: int, end: int, byte: u8)
    requires 0 <= start <= end <= input.len(),
        end == input.len() || input[end] == byte,
        forall|i: int| start <= i < end ==> input[i] != byte,
    ensures next_byte(input, start, byte) == end,
    decreases end - start,
{
    if start < end { next_byte_at(input, start + 1, end, byte); }
}


}
