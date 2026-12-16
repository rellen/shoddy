[
  parallel: true,
  skipped: true,
  tools: [
    # The laws in test/laws. Lynx gives each laws group the tag :laws, and
    # test/test_helper.exs excludes that tag from `mix test`. This tool starts
    # after :ex_unit, so the two tools do not compile the test build together.
    {:laws, "mix test --only laws", env: %{"MIX_ENV" => "test"}, deps: [:ex_unit]}
  ]
]
