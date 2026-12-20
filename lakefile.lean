import Lake
open Lake DSL

package «Teorema1552FiltrosMod5Mod32» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1552FiltrosMod5Mod32» where
  roots := #[`Teorema1552FiltrosMod5Mod32, `Teorema1552FiltrosMod5Mod32Verificado]
