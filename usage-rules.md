Shoddy is a library of small functions for tasks that occur frequently in
Elixir code. These rules tell an AI agent how to use the library correctly.
The documentation of each module gives the full description.

### General rules

- Use the standard library if it has a function for the task. Use Shoddy
  for a task that the standard library does not do in one call.
- The module names are in the plural: `Shoddy.Maps`, `Shoddy.Keywords`,
  `Shoddy.MapSets`, `Shoddy.Lists`, `Shoddy.Strings`, `Shoddy.DateTimes`.
  No module `Shoddy.Map` or `Shoddy.String` exists.
- The first argument is the value that the function operates on. Thus each
  function can be a step of a pipeline.
- A function raises `FunctionClauseError` for an argument of the wrong
  type, and `ArgumentError` for a wrong option. Do not rescue these errors.
  Correct the call. The functions of `Shoddy.Parse` are different. They
  return `{:error, :not_a_string}` for a value that is not a string.
- The functions compare with `===/2`. Thus `1` and `1.0` are two different
  keys.

### The suffix of a name

- `_if` tests a value that the function also uses. The value must be
  truthy, which means not `nil` and not `false`. Zero, `""` and `[]` are
  truthy.
- `_when` tests a condition that is a separate argument.
- `_present` tests that a value is not `nil`. Thus it keeps `false`.

Examples of these rules:

- `Shoddy.Maps.put_if/3` does not put `false`. For a field that can be
  `false`, use `Shoddy.Maps.put_present/3`.
- `Shoddy.then_if/3` takes a predicate, which is a function.
  `Shoddy.then_when/3` takes a condition that is a value. Each one raises
  `FunctionClauseError` for the other form.
- To treat `""` as no value, change it to `nil` first with
  `Shoddy.Strings.presence/1`.

### Results

- `Shoddy.Result` accepts `{:ok, value}`, `:ok`, `{:error, reason}` and
  `:error`. It does not accept a tuple of three elements. Give such a tuple
  to `Shoddy.Result.normalize/1` first.
- Use `Shoddy.Result.map_ok/2` for a function that returns a plain value.
  Use `Shoddy.Result.then_ok/2` for a function that returns a result.
- `Shoddy.Result.map_ok/2` and `Shoddy.Result.then_ok/2` do not call the
  function for a bare `:ok`. To continue after a bare `:ok`, use
  `Shoddy.Result.after_ok/2`.
- `Shoddy.Result.tap_ok/2` ignores the return value of its function. For a
  step that can fail, use `Shoddy.Result.then_keep/2`. It keeps the value
  before the step, and it returns the error of the step.
- To call a function that can fail for each element, use
  `Shoddy.Result.traverse/2`. It stops at the first error. With `Enum.map/2`
  and `Shoddy.Result.collect/2`, the function runs for each element, also
  after an error.
- `Shoddy.Result.collect/2` does not accept a map. For a map of results, use
  `Shoddy.Result.collect_map/1`. It returns the reason of each error.
- To get the value of a result or raise `ArgumentError`, use
  `Shoddy.Result.unwrap!/1`. To give your own message, use
  `Shoddy.Result.unwrap!/2`. Do not write a new function for this case.
- `Shoddy.Result.attempt/2` needs the option `:rescue` or the option
  `:catch`. It does not rescue each exception by default. It puts each
  return value into an ok tuple, also a result. Call
  `Shoddy.Result.flatten/1` to remove the extra tuple.
- The functions of `Shoddy.Parse` return `{:ok, value}` or
  `{:error, reason}`, and they examine the full text. Thus `"12px"` is an
  error. They do not trim the text. `Shoddy.Parse.integer!/2` and
  `Shoddy.Parse.float!/2` raise.
- To convert text into an atom, use `Shoddy.Parse.one_of/2` with the list of
  the allowed atoms. Do not use `String.to_atom/1` or
  `String.to_existing_atom/1`.
- The functions of `Shoddy.Env` raise an exception for an absent variable
  or a wrong value. Use them in `config/runtime.exs`, and give the option
  `:default` for an optional variable. Without a default, they raise
  `ArgumentError`, also for an absent variable. Give the option `:hint` to
  tell an operator how to correct the variable.
- `Shoddy.Env.boolean/2` accepts only `"true"` and `"false"`. To also accept
  `"1"` and `"0"`, give the option `digits: true`.
- `Shoddy.Numbers.mean/1` returns `{:ok, mean}`, or `{:error, :empty}` for an
  empty list.

### Functions that an agent can use incorrectly

- `Shoddy.Tagging.reply/2` and `Shoddy.Tagging.stop/2` take the reply or
  the reason first. At the end of a pipeline of the state, use
  `Shoddy.Tagging.reply_with/2` and `Shoddy.Tagging.stop_with/2`.
- Import `Shoddy.Tagging` with the option `:only`. In a module that imports
  `Plug.Conn`, do not import `Shoddy.Tagging.halt/1`.
- `Shoddy.Maps.get_and_increment/3` returns the count after the addition,
  and not the count before it. The result is `{count, map}`.
- `Shoddy.Maps.get_or_put_lazy/3` also returns `{value, map}`. Keep the
  map, or the new entry is lost.
- To change the string keys of a form into atom keys, use
  `Shoddy.Maps.take_as/2`. It makes no new atom.
- `Shoddy.Maps.deep_merge/2` merges only plain maps. It replaces a list and
  a keyword list.
- `Shoddy.DateTimes.between?/3` excludes the last value of the period.
  `Shoddy.DateTimes.within?/3` includes it, and it accepts `nil` for a
  period with no end.
- `Shoddy.DateTimes.floor/2`, `Shoddy.DateTimes.ceil/2`,
  `Shoddy.DateTimes.round/2`, `Shoddy.DateTimes.next_start/2` and
  `Shoddy.DateTimes.stream/3` accept a `DateTime` only in UTC. Convert the
  value with `DateTime.shift_zone/2` first.
- `Shoddy.MapSets.toggle/2` is for an event that asks for a change. For an
  event that carries the new state, use `Shoddy.MapSets.put_or_delete/3`.
- `Shoddy.Lists.index_by/3` raises `ArgumentError` if two elements have the
  same key. The option `:on_duplicate` changes this.
- `Shoddy.Lists.join_by/4` raises `ArgumentError` if two elements of the
  second list have the same key. To join each parent to its children, use
  `Shoddy.Lists.group_join_by/4`.
- For a date or a time in `Shoddy.Lists.sort_by_keys/2`, give the module
  also, as in `{:desc, & &1.inserted_at, DateTime}`.
- `Shoddy.Strings.truncate/3` counts graphemes, for text that a person
  reads. `Shoddy.Strings.truncate_bytes/2` counts bytes, and it is only for
  text. For binary data that is not text, use `binary_slice/3`.
- `Shoddy.Strings.upcase_first/1` keeps the rest of the string.
  `String.capitalize/1` changes the rest to lower case.
- `Shoddy.Strings.presence/1` changes only `""` to `nil`. For a field of a
  form, use `Shoddy.Strings.non_blank/1`. It also returns `nil` for a
  string of whitespace and for a value that is not a string.
  `Shoddy.Strings.blank?/1` raises for a value that is not `nil` and not a
  string.
- `Shoddy.Env.uri/2` returns the URL as a string. `Shoddy.Parse.uri/2`
  returns a `URI` struct.
- For a term in a log, use `Shoddy.Terms.shape/2`, and not `inspect/1`.
  `inspect/1` shows the data of the term.
- To show a refused form again, give the fields to
  `Shoddy.Maps.text_fields/1` first. Do not give the fields of the browser
  to the form with no change, because a field with a map makes the page fail.

### Tests

- To wait for a condition, use `assert Shoddy.Tests.eventually(fun)`. To
  wait until a process stops, use `Shoddy.Tests.await_down/2`. Do not use
  `Process.sleep/1`.
- `Shoddy.Tests.kill_and_wait/2` also stops the test if the process has a
  link to the test process. Call `Process.unlink/1` first.
- Use `Shoddy.Tests` only in an ExUnit test. A release does not contain
  ExUnit.
- `Shoddy.Tests.suspend/1`, `Shoddy.Tests.put_app_env/3` and
  `Shoddy.Tests.put_system_env/2` restore the old state at the end of the
  test. Call them from the test process or from a `setup` callback.
- Do not use `async: true` in a test module that calls
  `Shoddy.Tests.put_app_env/3` or `Shoddy.Tests.put_system_env/2`.
