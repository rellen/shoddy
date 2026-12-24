defmodule Shoddy.MixProject do
  use Mix.Project

  def project do
    [
      app: :shoddy,
      version: "0.3.0",
      elixir: "~> 1.19",
      start_permanent: Mix.env() == :prod,
      deps: deps(),
      aliases: aliases(),
      description: "Small functions for tasks that occur frequently in Elixir code.",
      name: "Shoddy",
      source_url: "https://github.com/rellen/shoddy",
      homepage_url: "https://rellen.github.io/shoddy/",
      docs: docs(),
      # `Shoddy.Tests` calls ExUnit, and ExUnit is not an application that
      # Shoddy needs. Thus Dialyzer finds ExUnit only with this option.
      dialyzer: [plt_local_path: "priv/plts", plt_add_apps: [:ex_unit]]
    ]
  end

  def cli do
    [preferred_envs: ["test.mutation": :test]]
  end

  defp aliases do
    [
      # Tell git to use the tracked hooks directory. Do not copy the file into
      # .git/hooks, because a copy does not change when a person changes the
      # tracked file.
      # Mix runs this command without a shell, so the command must be one
      # command with no operator.
      "hook.install": [
        "cmd git config core.hooksPath hooks"
      ],
      # Run mutation testing with muex. The command mix check does not run
      # this alias, so a mutation result cannot make a check fail. With the option
      # --fail-at 0, a low score does not make this alias fail. Each module
      # is small, and the default filter of muex skips a small module, so
      # --no-filter is necessary.
      "test.mutation": [
        "muex --no-filter --fail-at 0 --timeout 30000"
      ]
    ]
  end

  # The pages of `mix docs`. The groups follow Diátaxis. A tutorial is a
  # lesson, a how-to guide gives the steps of one task, a reference page gives
  # the facts, and an explanation gives the design and its reasons. The page of
  # each module is also a reference. See `docs/development.md`.
  defp docs do
    [
      main: "readme",
      extras: [
        "README.md",
        "docs/tutorials/get-started.md",
        "docs/how-to/transform-an-optional-value.md",
        "docs/how-to/build-a-map-from-optional-data.md",
        "docs/how-to/merge-nested-maps.md",
        "docs/how-to/transform-the-keys-and-values-of-a-map.md",
        "docs/how-to/change-the-entries-of-a-map.md",
        "docs/how-to/build-a-keyword-list-of-options.md",
        "docs/how-to/choose-the-first-available-value.md",
        "docs/how-to/treat-an-empty-string-as-no-value.md",
        "docs/how-to/shorten-a-string-for-display.md",
        "docs/how-to/prepare-a-string-for-output.md",
        "docs/how-to/parse-user-input.md",
        "docs/how-to/read-configuration-from-environment-variables.md",
        "docs/how-to/chain-operations-that-can-fail.md",
        "docs/how-to/return-a-tagged-tuple-from-a-callback.md",
        "docs/how-to/toggle-elements-in-a-selection.md",
        "docs/how-to/find-duplicates-in-a-list.md",
        "docs/how-to/index-a-list-by-a-key.md",
        "docs/how-to/paginate-a-list.md",
        "docs/how-to/calculate-an-average.md",
        "docs/how-to/sort-and-group-records-for-display.md",
        "docs/how-to/update-a-list-of-records.md",
        "docs/how-to/get-the-only-element-of-a-list.md",
        "docs/how-to/read-a-value-from-a-list-of-pairs.md",
        "docs/how-to/build-a-list-from-optional-parts.md",
        "docs/how-to/compare-time-values-of-different-precision.md",
        "docs/how-to/round-a-time-value-down.md",
        "docs/how-to/round-a-time-value-up.md",
        "docs/how-to/check-if-a-time-value-is-in-a-period.md",
        "docs/how-to/test-a-process.md",
        "docs/how-to/write-a-term-into-a-log.md",
        "docs/reference/conventions.md",
        {"usage-rules.md", title: "Usage rules"},
        "docs/explanation/design.md",
        "docs/development.md"
      ],
      groups_for_extras: [
        Tutorials: ~r"docs/tutorials/",
        "How-to guides": ~r"docs/how-to/",
        Reference: [~r"docs/reference/", "usage-rules.md"],
        Explanation: ~r"docs/explanation/",
        Development: ["docs/development.md"]
      ],
      groups_for_modules: [
        Values: [Shoddy, Shoddy.Strings, Shoddy.Parse, Shoddy.Numbers, Shoddy.Terms],
        Collections: [Shoddy.Maps, Shoddy.Keywords, Shoddy.MapSets, Shoddy.Lists],
        "Results and tagged tuples": [Shoddy.Result, Shoddy.Tagging],
        Configuration: [Shoddy.Env],
        "Dates and times": [Shoddy.DateTimes],
        Tests: [Shoddy.Tests]
      ]
    ]
  end

  defp deps do
    [
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:quokka, "~> 2.12", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:doctor, "~> 0.23.0", only: :dev, runtime: false},
      {:ex_check, "~> 0.16.0", only: :dev, runtime: false},
      {:ex_doc, "~> 0.40.1", only: :dev, runtime: false},
      {:laser_beam_tia, "~> 0.3.11", only: [:dev, :test], runtime: false},
      {:mix_audit, "~> 2.1", only: [:dev, :test], runtime: false},
      {:muex, "~> 0.11", only: [:dev, :test], runtime: false},
      {:lynx, "~> 0.3", only: :test},
      {:sobelow, "~> 0.14.1", only: [:dev, :test], runtime: false},
      {:stream_data, "~> 1.4", only: [:dev, :test], runtime: false}
    ]
  end
end
