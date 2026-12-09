import Lake
open Lake DSL

package ReedBarriers where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib ReedBarriers where
  srcDir := "."
  roots := #[`ReedBarriers]

lean_exe reedbarriers where
  root := `Main
