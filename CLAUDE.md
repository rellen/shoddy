# AI Agent Guidelines

## Critical: Write All Documentation in ASD-STE100

**All documentation in this repository must obey ASD-STE100 Simplified
Technical English. This rule is not optional. Do not write documentation in
any other style.**

This document says STE for ASD-STE100 after this point. STE keeps text
short, active, and unambiguous. A reader who does not speak
English as a first language can then read the text correctly. A machine
translation of the text also stays correct. A reader must never need to guess
what a sentence means.

This rule applies to all of these:

- `README.md` and every other Markdown file
- Every `@moduledoc`, `@doc`, and `@typedoc`
- Every code comment, in Elixir files and in shell scripts
- Every description in a `test` block or a `describe` block
- Every message that a script prints
- The `description` field in `mix.exs`

Obey these nine rules each time you write or change that text:

1. Write one instruction in one sentence. Keep a procedural sentence shorter
   than 20 words. Keep a descriptive sentence shorter than 25 words.
2. Use the active voice. Write "The function ignores a falsy value". Do not
   write "Falsy values are skipped".
3. Do not use the -ing form. Write "Functions that operate on maps". Do not
   write "Functions for working with maps". The -ing form is permitted only
   inside a technical name, such as "functional programming".
4. Write complete sentences. Do not remove words to make a sentence shorter.
   Give every sentence a subject.
5. Use articles. Write "an ok tuple". Do not write "ok tuple".
6. Use one term for one thing. Do not use a second word for variety. This
   repository says "puts a value into". It never says "wraps a value in".
   It says "returns" for the result of a function. It never says "gives
   back".
7. Do not use slang, idiom, or undefined jargon. Define each technical term
   at the place where you first use it.
8. Keep the punctuation simple. Do not use an em dash. Do not use a slash
   between two words. Use a vertical list for complex text.
9. Do not use an abbreviation that this repository does not define. Write
   "for example". Do not write "e.g.".

There is one permitted exception. The summary line of a `@doc` can keep the
usual Elixir form. That line can start with a verb, as in "Applies a function
to a value". That line is the title of the entry in the generated
documentation, and STE permits a short form in a title.

Read your text again before each commit. Check it against the nine rules
above. A change that adds documentation in another style is not complete.

## Commit Messages

- Use the conventional commits format: `type(scope): description`.
- Use one of these types: `feat`, `fix`, `docs`, `refactor`, `test`, `chore`,
  `ci`.
- Keep the subject line shorter than 72 characters.
- Write the subject in the imperative mood. For example, write "add feature",
  not "added feature".
- Add a body to each commit that is not trivial. In the body, tell why you
  made the change.
- Write the body in ASD-STE100. Obey the rules in the first section.

## Versions and Releases

- Change the version in `mix.exs` only in a release. Do not change it in
  another pull request.
- If a pull request changes the behavior of the library, add one line for
  each change to the section "Unreleased" of `CHANGELOG.md`. A change to the
  documentation, the tests or the workflow alone does not need a line.
- Start the line of a breaking change with "Breaking:". A breaking change is
  a change that can make correct code of a caller fail. For example, a new
  name for a module or a function is a breaking change. The removal of a
  function is also a breaking change.
- Make each release in a separate pull request. That pull request does these
  steps:
  1. It selects the new version with the rules below.
  2. It changes the version in `mix.exs`.
  3. It gives the section "Unreleased" of `CHANGELOG.md` the new version and
     the date as its title. It then adds a new section "Unreleased" with no
     lines.
- After the merge of a release, add a tag with the version to the merge
  commit. For example, the tag of version 0.4.0 is `v0.4.0`.
- While the major version is 0, select the version with these rules:
  - A breaking change increases the minor version. For example, 0.3.0
    becomes 0.4.0.
  - Another change increases the patch version. For example, 0.3.0 becomes
    0.3.1.
- From version 1.0.0, obey Semantic Versioning:
  - A breaking change increases the major version.
  - A new function increases the minor version.
  - A correction increases the patch version.

## How to Work on This Project

- This project uses Elixir. Mix is the build tool.
- Run `mix format && mix check --no-retry` before each commit. This command
  formats the code and does all the checks.
- Use `mix check --no-retry`. It does all the checks in parallel. The checks
  include the compiler, the tests, Credo, and Dialyzer.
- Do not run `mix test`, `mix compile --warnings-as-errors`, or `mix credo` as
  separate commands. `mix check` does all of them.
- Run `mix hook.install` one time in each new clone. That command tells git to
  use the `hooks` directory of this project. Git then runs `mix check` before
  each push.
- The tests need Lean, because the laws in `test/laws` use Lynx. Elan
  installs Lean. Put `~/.elan/bin` on the PATH before you compile the tests.
- `mix test` does not run the laws. Run them with `mix test --only laws`.
  `mix check` runs them. A proof must not cause a Lean warning, because a
  Lean warning makes `mix check` crash.
- Run `mix test.mutation` to find a gap in the tests. This alias runs muex,
  which is a tool for mutation testing. The command `mix check` does not run
  this alias. A low score does not make this alias fail. A run takes about
  one minute.
- Mutation testing makes many copies of the code. Each copy has one small
  change, and it is a mutant. If a test fails for a mutant, the tests kill
  that mutant. If no test fails, the mutant survives, and the tests have a
  gap. Examine each mutant that survives.
- Do not trust the count of invalid mutants. Muex sometimes reports a mutant
  as invalid, although the mutant compiles and the tests kill it. Two runs of
  the same code can give different invalid mutants.
- The workflow `.github/workflows/check.yml` runs each tool of `mix check` for
  each pull request, in separate jobs. A defect that one tool finds makes the
  check fail.
- The job `mutation` of that workflow runs `mix test.mutation` after the
  tests succeed. That job reports the result, and it never makes a check fail.
  It puts a warning on the line of each mutant that survives.
- For a pull request, the job `mutation` also posts its summary as a comment.
  The job keeps one comment for each pull request, and each run replaces its
  text. The comment names the commit that it describes.
- The workflow has its own copy of the versions of `.tool-versions`. Change
  the versions in `.tool-versions`, `devenv.nix` and the workflow together.
- After a push to `main`, the job `pages` of that workflow puts the site of
  `mix docs` on GitHub Pages. The job runs only when each check succeeded.
- The documents in `docs` follow Diátaxis. Put a new document into the
  directory of its type, and add it to `mix.exs` and `README.md`.
  `docs/development.md` gives the four types.
- Each new public function needs a reference, a how-to guide and, for an
  unusual decision, an explanation. The section "Document a new function"
  of `docs/development.md` gives the steps.
- `usage-rules.md` gives rules for an AI agent that uses the library. If an
  agent can use a new function incorrectly, add one rule to that file. Keep
  the file short.
- Run each example of a new document before you commit it. No test runs
  the examples of a document in `docs`.

## Code Style

- Obey the usual Elixir conventions and the `.formatter.exs` file of the
  project, if that file is present.
- Write every comment, `@moduledoc`, `@doc`, `@typedoc`, and test
  description in ASD-STE100. Obey
  the rules in the first section.
- Do not add a dependency before you discuss it with the maintainer.
- Keep each module small. Give each module one clear purpose.

## Branch Strategy

- Make each feature branch from `main`.
- Give each branch a descriptive name. Put the change type at the start of the
  name. For example: `feat/add-parser` or `fix/timeout-issue`.

## Pull Requests

- GitHub merges each pull request with "Rebase and merge". Keep the branch
  of each pull request in a form that GitHub can rebase onto the base
  branch.
- Do not put a merge commit into the branch of a pull request. Do not merge
  the base branch into it.
- When the base branch changes, rebase the branch onto the base branch.
  Then push the branch with `git push --force-with-lease`.
- Keep one commit in each pull request, unless the maintainer asks for more.
- Before you report that a pull request is ready, make sure that GitHub
  shows no merge conflict.

## Stacked Pull Requests

- Split a change with more than one concern into a stack of pull requests.
  A stack is a chain of branches. Each branch has one pull request, and the
  base of that pull request is the branch below it. A reviewer then reads
  the diff of one layer at a time.
- Use the `gh stack` extension of the GitHub CLI. Install it with
  `gh extension install github/gh-stack`.
- Run `git config rerere.enabled true` and
  `git config remote.pushDefault origin` one time in each clone.
- Put the foundation at the bottom of the stack. Put each change that
  depends on it in a layer above it.
- Give each layer a branch name that obeys the section "Branch Strategy".
- Run `mix format && mix check --no-retry` on each layer before you commit
  it. Each layer must pass the checks alone.
- An agent must not run a `gh stack` command that opens a prompt. Use only
  these forms:
  - `gh stack init <branch>...`
  - `gh stack add <branch>`
  - `gh stack submit --auto`
  - `gh stack view --json`
  - `gh stack merge <number> --yes`
- To change a lower layer, check out that layer and commit the change. Then
  run `gh stack rebase --upstack` and `gh stack push`.
- Merge a stack with `gh stack merge`. The command `gh pr merge` cannot
  merge a stack.
- `gh stack submit` needs the GraphQL API of GitHub. If that API is not
  available, open each pull request with the REST API. Set the base of each
  pull request to the branch below it. Then link the pull requests with
  `POST /repos/rellen/shoddy/stacks`. Give the numbers in the field
  `pull_requests`, from the bottom to the top.
