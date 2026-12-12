# Teorema #871 de MILO — Exclusión de la franja inicial `row0` (`615` pares) en el caso aislado `T1, k = 1` de $N_3$

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador Lean 4 / Lean 4 identifier:** `CuadradosMagicos3x3.Nivel3.Seccion8_54.AisladoT1K1.row0`  
**Fuente interna / Internal source:** `FORMAL_N3/AisladoT1K1_8_54.lean` (líneas 42–43, Sección 8.54)  
**Dominio / Domain:** Cuadrados mágicos $3 \times 3$ de cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas, primitividad), Nivel 3 ($N_3$: centros triprimos $E = p^{2a} q^{2b} r^{2c}$).

---

## Español — Resumen científico

Este paquete certifica de forma autocontenida y formalmente verificada en **Lean 4.36.0 + Mathlib** el **Teorema #871 del Índice Maestro de MILO** (`row0`), perteneciente a la Sección 8.54 del Nivel 3 ($N_3$) en el caso aislado `T1, k = 1`.

### Enunciado y contenido matemático

En el bloque `AisladoT1K1` de $N_3$ (Sección 8.54), la cota estructural
$$(289^2 + 1)^2 \le 4 g^2$$
impone la cota inferior entera $|g| \ge 41761$ (pues $289^2 + 1 = 83522 = 2 \cdot 41761$). El Teorema `#871` (`row0`) certifica por evaluación exacta en el núcleo de Lean 4 (`decide +kernel`, `0` axiomas) la eliminación completa de la franja inicial de $5 \times 123 = 615$ pares $(g, k) \in [41761, 41765] \times [13908, 14030]$ para el sistema diofántico
$$k^2 + L^2 = 289 N, \qquad 9 k^2 + L^2 = g^2, \qquad 17 \nmid g.$$

Junto con el extracto puro de `row0`, el archivo verificado demuestra cuatro motores estructurales y un Teorema Maestro:

1. **Motor 1 (`identidades_y_cota_inferior_41761_871`):** deduce las identidades exactas $g^2 - 8 k^2 = k^2 + L^2 = 289 N$, $g^2 - 9 k^2 = L^2$, la divisibilidad $289 \mid (g^2 - 8 k^2)$ y la cota entera óptima $(289^2 + 1)^2 \le 4 g^2 \implies 41761 \le |g|$.
2. **Motor 2 (`exclusion_diofantica_franja_row0_871`):** puente algebraico que convierte el certificado booleano `row0` en la exclusión diofántica incondicional en $\mathbb{N}$ para todo $(g, k, L, N)$ con $41761 \le g \le 41765$, $13908 \le k \le 14030$, $17 \nmid g$, $k^2 + L^2 = 289 N$ y $9 k^2 + L^2 = g^2$.
3. **Motor 3 (`clasificacion_por_causa_615_pares_871`):** partición exhaustiva exacta de los $615$ pares:
   - $0$ pares con $17 \mid g$ (los cinco valores $41761,\dots,41765$ son congruentes con $9,10,11,12,13 \pmod{17}$);
   - $547$ pares eliminados por el corte geométrico $g^2 < 9 k^2$;
   - $68$ pares con $g^2 \ge 9 k^2$, eliminados en su totalidad ($68/68$) por el filtro modular $289 \nmid (g^2 - 8 k^2)$;
   - $0$ pares supervivientes.
4. **Motor 4 (`testigos_frontera_y_necesidad_871`):**
   - **Testigo de frontera $(41761, 13920)$:** cumple $41761^2 - 9 \cdot 13920^2 = 83521 = 289^2$ (cuadrado perfecto $L = 289$) y $41761 \equiv 9 \pmod{17}$, pero $(41761^2 - 8 \cdot 13920^2) \bmod 289 = 281 \neq 0$, probando que el filtro módulo $289$ es indispensable;
   - **Corte inmediato:** $(41761, 13921)$ satisface $41761^2 < 9 \cdot 13921^2$;
   - **Contraejemplo al retirar simultáneamente las dos restricciones:** el sistema admite la solución $(g, k, L, N) = (17, 0, 17, 1)$, que incumple tanto $17 \nmid g$ como $g \ge 41761$.
5. **Teorema Maestro (`teorema_871_maestro_franja_row0_aislado_t1_k1`):** conjunción formal exacta de `row0`, la cota $41761 \le |g|$, la exclusión diofántica de los $615$ pares y la partición $615 = 547 + 68$.

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente la franja inicial `row0` ($615$ pares) dentro del bloque `AisladoT1K1` de la Sección 8.54 de $N_3$. **No** cierra globalmente el Nivel 3 ($N_3$) ni resuelve el problema general $9/9$ de cuadrados mágicos de cuadrados $3 \times 3$ con $\omega(E) \ge 4$, ambos explícitamente abiertos.

---

## English — Scientific Summary

This self-contained package formally certifies **MILO Master Index Theorem #871** (`row0`, Section 8.54 of Level 3 / $N_3$, isolated case `T1, k = 1`) in **Lean 4.36.0 + Mathlib**.

In the strictly positive $3 \times 3$ magic square of squares problem ($+z^2 > 0$, 8 magic sums), the bound $(289^2 + 1)^2 \le 4 g^2$ forces $|g| \ge 41761$. Theorem `#871` (`row0`) certifies via kernel-checked decidability (`decide +kernel`, `0` axioms) that all $5 \times 123 = 615$ pairs $(g, k) \in [41761, 41765] \times [13908, 14030]$ are excluded for the Diophantine system
$$k^2 + L^2 = 289 N, \qquad 9 k^2 + L^2 = g^2, \qquad 17 \nmid g.$$
The verified module complements `row0` with four structural theorems (exact identities & optimal lower bound $|g| \ge 41761$, unconditional Diophantine exclusion over $\mathbb{N}$, exact cause partition $615 = 547 + 68$ with $0$ survivors, and the boundary witness $(41761, 13920)$ where $g^2 - 9 k^2 = 289^2$ yet $289 \nmid (g^2 - 8 k^2)$) plus a Master Theorem.

**Honest scope delimitation:** This result unconditionally closes the initial strip `row0` ($615$ pairs) of Section 8.54 (`AisladoT1K1`) in $N_3$. It does **not** close $N_3$ globally, nor does it resolve the general $9/9$ problem ($\omega(E) \ge 4$), which remain open.

---

## Verificación formal en Lean 4.36.0 + Mathlib

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Compilación serial:** `EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, `0 native_decide`
- **Axiomas (`#print axioms`):**
  - `row0`: `0` axiomas (ninguno)
  - `clasificacion_por_causa_615_pares_871`: `[propext]`
  - `identidades_y_cota_inferior_41761_871`, `exclusion_diofantica_franja_row0_871`, `testigos_frontera_y_necesidad_871`, `teorema_871_maestro_franja_row0_aislado_t1_k1`: `[propext, Classical.choice, Quot.sound]`

## Contenido del paquete (12 archivos)

1. `Articulo_Cientifico_Teorema_871.pdf` — Artículo científico compilado (A4).
2. `Articulo_Cientifico_Teorema_871.tex` — Fuente LaTeX del artículo científico.
3. `Demostracion_Completa_Teorema_871.pdf` — Demostración completa paso a paso (A4).
4. `Demostracion_Completa_Teorema_871.tex` — Fuente LaTeX de la demostración completa.
5. `README.md` — Documentación científica bilingüe (Español/English).
6. `Teorema871FranjaRow0AisladoT1K1.lean` — Extracto puro del Teorema `#871` (`row0`).
7. `Teorema871FranjaRow0AisladoT1K1Verificado.lean` — Objetivo Lake con los 4 motores estructurales y el Teorema Maestro.
8. `VERIFICACION_FINAL_LEAN.txt` — Dictamen de verificación formal y tabla de axiomas.
9. `verificacion_lean_registro.txt` — Registro literal de compilación en Lean 4.36.0.
10. `lakefile.lean` — Configuración del paquete Lake `«Teorema871FranjaRow0AisladoT1K1»`.
11. `lake-manifest.json` — Manifiesto sincronizado con el commit exacto de Mathlib.
12. `lean-toolchain` — Fijación de versión `leanprover/lean4:v4.36.0`.
