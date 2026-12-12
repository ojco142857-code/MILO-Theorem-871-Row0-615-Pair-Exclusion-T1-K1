import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Teorema871FranjaRow0AisladoT1K1

/-!
# Teorema #871 de MILO — Certificado de exclusión de la franja inicial `row0` (`615` pares) en el caso aislado `T1, k = 1` (`row0`)
# Objetivo Lake verificado con los 4 motores estructurales y Teorema Maestro

Proyecto MILO — Cuadrados Mágicos de Cuadrados Perfectos 3×3 (dominio estrictamente positivo +z² > 0).
Sección 8.54, Nivel 3 (`N3`).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_54.AisladoT1K1

/-- **Motor 1 — Identidades diofánticas del caso aislado `T1, k = 1` y cota inferior `|g| ≥ 41761`:**
1. Si `K² + L² = 289 * N` y `9 * K² + L² = g²` en `ℤ`, entonces `g² - 289 * N = 8 * K²`
   (y por tanto `289 ∣ (g² - 8 * K²)`) y `9 * (289 * N) - g² = 8 * L²`;
2. Si `(289² + 1)² ≤ 4 * g²`, entonces `41761 ≤ g.natAbs` (origen exacto del inicio de `row0`). -/
theorem identidades_y_cota_inferior_41761_871
    (K L g N : ℤ)
    (h1 : K ^ 2 + L ^ 2 = 289 * N) (h2 : 9 * K ^ 2 + L ^ 2 = g ^ 2)
    (hc : ((289 : ℤ) ^ 2 + 1) ^ 2 ≤ 4 * g ^ 2) :
    (g ^ 2 - 289 * N = 8 * K ^ 2 ∧ 9 * (289 * N) - g ^ 2 = 8 * L ^ 2 ∧
      (289 : ℤ) ∣ (g ^ 2 - 8 * K ^ 2)) ∧
    41761 ≤ g.natAbs := by
  have ha : g ^ 2 - 289 * N = 8 * K ^ 2 := by linarith
  have hb : 9 * (289 * N) - g ^ 2 = 8 * L ^ 2 := by linarith
  have hdvd : (289 : ℤ) ∣ (g ^ 2 - 8 * K ^ 2) := ⟨N, by linarith⟩
  have h41761 : 41761 ≤ g.natAbs := by
    by_contra hlt
    have hh : (g.natAbs : ℤ) ≤ 41760 := by omega
    have hsq : (g.natAbs : ℤ) ^ 2 = g ^ 2 := Int.natAbs_sq g
    have h0 : 0 ≤ (g.natAbs : ℤ) := Int.natCast_nonneg _
    have hle : (g.natAbs : ℤ) ^ 2 ≤ 41760 ^ 2 := by nlinarith
    nlinarith
  exact ⟨⟨ha, hb, hdvd⟩, h41761⟩

/-- **Motor 2 — Exclusión diofántica incondicional de toda la franja `row0` (`615` pares):**
Para cualesquiera `g, k, L, N : ℕ` en la franja `41761 ≤ g ≤ 41765` y `13908 ≤ k ≤ 14030`,
si `g % 17 ≠ 0`, `k² + L² = 289 * N` y `9 * k² + L² = g²`, entonces `False`. -/
theorem exclusion_diofantica_franja_row0_871
    (g k L N : ℕ)
    (hg1 : 41761 ≤ g) (hg2 : g ≤ 41765)
    (hk1 : 13908 ≤ k) (hk2 : k ≤ 14030)
    (h17 : g % 17 ≠ 0)
    (hsum : k * k + L * L = 289 * N)
    (hsq : 9 * k * k + L * L = g * g) : False := by
  let a := g - 41761
  let b := k - 13908
  have ha_lt : a < 5 := Nat.sub_lt_left_of_lt_add hg1 (Nat.lt_succ_of_le hg2)
  have hb_lt : b < 123 := Nat.sub_lt_left_of_lt_add hk1 (Nat.lt_succ_of_le hk2)
  have hg_eq : 41761 + a = g := Nat.add_sub_of_le hg1
  have hk_eq : 13908 + b = k := Nat.add_sub_of_le hk1
  have h1 := (List.all_eq_true.mp row0) a (List.mem_range.mpr ha_lt)
  have h2_raw : test (0 + a) b = true := (List.all_eq_true.mp h1) b (List.mem_range.mpr hb_lt)
  rw [Nat.zero_add] at h2_raw
  unfold test at h2_raw
  dsimp only at h2_raw
  rw [hg_eq, hk_eq] at h2_raw
  have h2 := of_decide_eq_true h2_raw
  have h8k_add : 8 * k * k + 289 * N = g * g := by
    calc 8 * k * k + 289 * N = 8 * k * k + (k * k + L * L) := by rw [hsum]
      _ = 9 * k * k + L * L := by ring
      _ = g * g := hsq
  have h8k : g * g - 8 * k * k = 289 * N :=
    Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact h8k_add.symm)
  have hmod : (g * g - 8 * k * k) % 289 = 0 := by rw [h8k]; exact Nat.mul_mod_right 289 N
  have hw : g * g - 9 * k * k = L * L :=
    Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact hsq.symm)
  have hsqrt : Nat.sqrt (g * g - 9 * k * k) ^ 2 = g * g - 9 * k * k := by
    rw [hw, Nat.sqrt_eq, sq]
  have hge : ¬ (g * g < 9 * k * k) := Nat.not_lt.mpr (Nat.le.intro hsq)
  rcases h2 with h2 | h2 | h2 | h2
  · exact h17 h2
  · exact h2 hmod
  · exact h2 hsqrt
  · exact hge h2

/-- **Motor 3 — Partición exacta de los `615` pares de `row0` por causa de exclusión:**
Certifica la descomposición exhaustiva de los `5 × 123 = 615` pares `(g, k)` en `row0`:
1. Ninguno de los `5` valores de `g ∈ [41761, 41765]` es múltiplo de `17` (`0` pares por `g % 17 = 0`);
2. Exactamente `547` pares quedan excluidos por el corte geométrico `g² < 9 k²`;
3. Los `68` pares restantes con `g² ≥ 9 k²` quedan excluidos en su totalidad (`68/68`) por el filtro
   modular `289 ∤ (g² - 8 k²)` (`0` supervivientes a `g² ≥ 9 k² ∧ 289 ∣ (g² - 8 k²)`). -/
theorem clasificacion_por_causa_615_pares_871 :
    ((List.range 5).map fun _ => (List.range 123).length).sum = 615 ∧
    ((List.range 5).filter fun a => decide ((41761 + a) % 17 = 0)).length = 0 ∧
    ((List.range 5).map fun a =>
      ((List.range 123).filter fun b =>
        decide ((41761 + a) * (41761 + a) < 9 * (13908 + b) * (13908 + b))).length).sum = 547 ∧
    ((List.range 5).map fun a =>
      ((List.range 123).filter fun b =>
        decide (9 * (13908 + b) * (13908 + b) ≤ (41761 + a) * (41761 + a) ∧
          ((41761 + a) * (41761 + a) - 8 * (13908 + b) * (13908 + b)) % 289 ≠ 0)).length).sum = 68 ∧
    ((List.range 5).map fun a =>
      ((List.range 123).filter fun b =>
        decide (9 * (13908 + b) * (13908 + b) ≤ (41761 + a) * (41761 + a) ∧
          ((41761 + a) * (41761 + a) - 8 * (13908 + b) * (13908 + b)) % 289 = 0)).length).sum = 0 := by
  decide +kernel

/-- **Motor 4 — Testigo de frontera `(41761, 13920)` y contraejemplo al retirar ambas restricciones:**
1. En el borde geométrico `(g, k) = (41761, 13920)`, la diferencia `g² - 9 k² = 83521 = 289²` es un
   cuadrado perfecto (`L = 289`) y `41761 % 17 = 9 ≠ 0`, pero `(g² - 8 k²) % 289 = 281 ≠ 0`, lo que
   muestra que el filtro módulo `289` es indispensable para descartar este par.
2. En el paso siguiente `(41761, 13921)` ya opera el corte geométrico `41761² < 9 · 13921²`.
3. Contraejemplo al retirar simultáneamente las dos restricciones: el sistema `k² + L² = 289 N`,
   `9 k² + L² = g²` admite la solución `(g, k, L, N) = (17, 0, 17, 1)`, que incumple tanto
   `17 ∤ g` como `g ≥ 41761`. -/
theorem testigos_frontera_y_necesidad_871 :
    (41761 * 41761 - 9 * 13920 * 13920 = 289 * 289 ∧
      41761 % 17 = 9 ∧
      (41761 * 41761 - 8 * 13920 * 13920) % 289 = 281) ∧
    (41761 * 41761 < 9 * 13921 * 13921) ∧
    (0 * 0 + 17 * 17 = 289 * 1 ∧ 9 * 0 * 0 + 17 * 17 = 17 * 17 ∧ 17 % 17 = 0) := by
  norm_num

/-- **Teorema Maestro — Teorema #871 de MILO (`row0`):**
Reúne exactamente cuatro afirmaciones formales:
1. El certificado booleano `row0` sobre los `5 × 123 = 615` pares de la franja inicial;
2. La cota inferior `41761 ≤ g.natAbs` deducida de `(289² + 1)² ≤ 4 g²`;
3. La exclusión diofántica incondicional en `ℕ` para todo `(g, k, L, N)` en `[41761, 41765] × [13908, 14030]`
   con `g % 17 ≠ 0`, `k² + L² = 289 N` y `9 k² + L² = g²`;
4. La partición exacta `615 = 547 + 68` (`547` por `g² < 9 k²` y `68` por `289 ∤ (g² - 8 k²)`). -/
theorem teorema_871_maestro_franja_row0_aislado_t1_k1 :
    ((List.range 5).all (fun j => (List.range 123).all (test (0 + j))) = true) ∧
    (∀ g : ℤ, ((289 : ℤ) ^ 2 + 1) ^ 2 ≤ 4 * g ^ 2 → 41761 ≤ g.natAbs) ∧
    (∀ g k L N : ℕ, 41761 ≤ g → g ≤ 41765 → 13908 ≤ k → k ≤ 14030 →
      g % 17 ≠ 0 → k * k + L * L = 289 * N → 9 * k * k + L * L = g * g → False) ∧
    (((List.range 5).map fun _ => (List.range 123).length).sum = 615 ∧
     ((List.range 5).map fun a =>
       ((List.range 123).filter fun b =>
         decide ((41761 + a) * (41761 + a) < 9 * (13908 + b) * (13908 + b))).length).sum = 547 ∧
     ((List.range 5).map fun a =>
       ((List.range 123).filter fun b =>
         decide (9 * (13908 + b) * (13908 + b) ≤ (41761 + a) * (41761 + a) ∧
           ((41761 + a) * (41761 + a) - 8 * (13908 + b) * (13908 + b)) % 289 ≠ 0)).length).sum = 68) := by
  refine ⟨row0, ?_, exclusion_diofantica_franja_row0_871,
          ⟨clasificacion_por_causa_615_pares_871.1,
           clasificacion_por_causa_615_pares_871.2.2.1,
           clasificacion_por_causa_615_pares_871.2.2.2.1⟩⟩
  intro g hc
  by_contra hlt
  have hh : (g.natAbs : ℤ) ≤ 41760 := by omega
  have hsq : (g.natAbs : ℤ) ^ 2 = g ^ 2 := Int.natAbs_sq g
  have h0 : 0 ≤ (g.natAbs : ℤ) := Int.natCast_nonneg _
  have hle : (g.natAbs : ℤ) ^ 2 ≤ 41760 ^ 2 := by nlinarith
  nlinarith

#print axioms row0
#print axioms identidades_y_cota_inferior_41761_871
#print axioms exclusion_diofantica_franja_row0_871
#print axioms clasificacion_por_causa_615_pares_871
#print axioms testigos_frontera_y_necesidad_871
#print axioms teorema_871_maestro_franja_row0_aislado_t1_k1

end CuadradosMagicos3x3.Nivel3.Seccion8_54.AisladoT1K1
