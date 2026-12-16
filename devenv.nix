{ pkgs, lib, ... }:

{
  languages.erlang = {
    enable = true;
    package = pkgs.beam.interpreters.erlang_29;
  };
  languages.elixir = {
    enable = true;
    package = pkgs.beam.packages.erlang_29.elixir_1_20;
  };
  # Elan installs the Lean version of the file lean-toolchain. The tests use
  # Lynx, and Lynx needs Lean.
  packages = [ pkgs.elan ];
}
