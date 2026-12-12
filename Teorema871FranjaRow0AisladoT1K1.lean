import Mathlib.Data.Nat.Basic

/-!
# Teorema #871 del Índice Maestro de MILO — Extracto puro (`row0`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/AisladoT1K1_8_54.lean`, líneas 36–42 (Sección 8.54, caso aislado `T1, k = 1` en `N3`).

Enunciado:
Sobre la primera franja `g ∈ {41761, 41762, 41763, 41764, 41765}` (`5` valores) y
`k ∈ [13908, 14030]` (`123` valores, `615` pares en total), todo par `(g, k)` satisface
el predicado de exclusión `test (0 + j) b = true`:
  `g % 17 = 0 ∨ (g*g - 8*k*k) % 289 ≠ 0 ∨ Nat.sqrt (g*g - 9*k*k) ^ 2 ≠ g*g - 9*k*k ∨ g*g < 9*k*k`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_54.AisladoT1K1

def test (a b : ℕ) : Bool :=
  let g := 41761 + a
  let k := 13908 + b
  let w := g * g - 9 * k * k
  decide (g % 17 = 0 ∨ (g * g - 8 * k * k) % 289 ≠ 0 ∨ Nat.sqrt w ^ 2 ≠ w ∨ g * g < 9 * k * k)

theorem row0 :
    (List.range 5).all (fun j => (List.range 123).all (test (0 + j))) = true := by
  decide +kernel

#print axioms row0

end CuadradosMagicos3x3.Nivel3.Seccion8_54.AisladoT1K1
