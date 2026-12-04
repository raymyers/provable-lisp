{
  description = "Provable Lisp: a typed Lisp whose proofs are checked by Metamath Zero";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs";
    naersk = {
      url = "github:nmattia/naersk";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    fenix = {
      url = "github:nix-community/fenix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    flake-utils.url = "github:numtide/flake-utils";
    # Metamath Zero: mm0-rs (compiles the base theory), mm0-c (the checker)
    # and the crates provable reads .mmb with. Keep this revision the same as in
    # src/provable/Cargo.toml and build.sh (MM0_REV).
    mm0 = {
      url = "github:digama0/mm0/0d414c0bfdaaeb7fea571895127abc1fa5a3d956";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, naersk, fenix, flake-utils, mm0 }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        f = fenix.packages.${system};
        rust = f.combine [
          f.stable.cargo f.stable.rustc f.stable.rust-std f.stable.clippy f.stable.rustfmt
          f.stable.rust-src f.targets.wasm32-unknown-unknown.stable.rust-std
        ];
        naersk-lib = naersk.lib.${system}.override { cargo = rust; rustc = rust; };
      in rec {
        # `nix build .#mm0-rs`
        packages.mm0-rs = naersk-lib.buildPackage {
          root = "${mm0}/mm0-rs";
          singleStep = true;
        };

        # `nix develop`: everything build.sh, apps/web/build.sh and the gate use
        devShells.default = pkgs.mkShell {
          buildInputs = [
            rust
            pkgs.rust-analyzer
            pkgs.nodejs
            pkgs.python3  # test/extract/run.sh
            pkgs.emscripten
            packages.mm0-rs
          ];
          MM0_SRC = "${mm0}";
        };
      });
}
