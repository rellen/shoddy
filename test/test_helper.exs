# The laws in test/laws need Lean and take some minutes. Thus `mix test`
# excludes them. `mix test --only laws` runs them, and `mix check` runs that
# command as the tool :laws.
ExUnit.start(exclude: [:laws])
