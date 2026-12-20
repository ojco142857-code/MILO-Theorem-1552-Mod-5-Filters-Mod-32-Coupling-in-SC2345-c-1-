# Teorema #1552 de MILO (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`) — Filtros exactos módulo $5$ en `#2–#5 SC` y cierre cruzado $\bmod\,5 \times \bmod\,32$

## Español

### Descripción científica

Este paquete autocontenido documenta y verifica formalmente el **Teorema #1552** del Índice Maestro de MILO (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`, Sección `8.159`, `FORMAL_N3/ProyeccionDosBloquesC1_y_Delta48C2_8_159.lean`, líneas 288–419) dentro del programa sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($9/9$, $+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad).

En el Nivel 3 ($\omega(E) = 3$), para las configuraciones `#2–#5 SC` (`EqD:r`) de la rama $c = 1$, la congruencia $(g_1^2 + g_2^2) \equiv V W^2 \pmod 5$ con $5 \nmid W$ fija unívocamente el parámetro $k$:
- **Rama directa** ($g_1 = \pm k W$, $k \in \{1, 2\}$): $V \bmod 5 \in \{1, 2\} \implies k = 1$, y $V \bmod 5 \in \{3, 4\} \implies k = 2$.
- **Rama conjugada** ($|g_1 \pm g_2| = k W$, $k \in \{1, 3\}$): $V \bmod 5 \in \{1, 3\} \implies k = 1$, y $V \bmod 5 \in \{2, 4\} \implies k = 3$.
- **Cierre cruzado $\bmod\,5 \times \bmod\,32$** (rama directa, $W > 0$, $W \equiv 1 \pmod{16}$, $g_1^2 + g_2^2$ impar): $V \bmod 5 \in \{1, 2\} \implies (g_1^2 + g_2^2) \bmod 32 \notin \{13, 21, 29\}$, y $V \bmod 5 \in \{3, 4\} \implies 4 W^2 < g_1^2 + g_2^2$.

### Resultados certificados en este paquete

1. **Extracto puro (`Teorema1552FiltrosMod5Mod32.lean`):** `filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159` verificado en Lean 4.36.0 + Mathlib con `0 sorry` y sin `native_decide`.
2. **Motor 1 (`clasificacion_exacta_mod32_directa_1552`):** clasificación completa de residuos $\bmod\,32$ en rama directa: $\{1, 5, 17\}$ si $V \bmod 5 \in \{1, 2\}$ y $\{5, 13, 21, 29\}$ si $V \bmod 5 \in \{3, 4\}$.
3. **Motor 2 (`cierre_cota_4W2_y_prohibidos_1552`):** cierre directo bajo $g_1^2 + g_2^2 \le 4 W^2$ (excluye $V \bmod 5 \in \{3, 4\}$).
4. **Motor 3 (`cota_estricta_rama_conjugada_9W2_1552`):** contraparte exacta en rama conjugada: $V \bmod 5 \in \{2, 4\}$ y $g_1^2 + g_2^2$ impar fuerzan $k = 3$ y $9 W^2 < 2 (g_1^2 + g_2^2)$.
5. **Motor 4 (`testigos_realizacion_y_necesidad_1552`):** realizaciones exactas en $W = 17$ de los tres residuos $\{1, 5, 17\} \bmod 32$ ($g_2 = 0, 2, 20$) y del caso $k = 2$ ($S = 1\,157 > 4 \cdot 17^2$), junto con contraejemplos de necesidad de $W \equiv 1 \pmod{16}$ ($W = 3, S = 13$) y $5 \nmid W$ ($W = 5, k = 2, V = 1$).
6. **Teorema Maestro (`teorema_1552_maestro`):** conjunción certificada del Teorema `#1552` y sus motores estructurales.

### Alcance honesto

Este paquete certifica incondicionalmente los filtros $\bmod\,5$, la clasificación $\bmod\,32$ en rama directa y las cotas estrictas $4 W^2 < S$ y $9 W^2 < 2 S$ en `#2–#5 SC`. Permanecen abiertos los regímenes con $V \bmod 5 = 0$ o residuos $\{1, 5, 17\} \bmod 32$, el cierre global de $N_3$ y el problema general $9/9$ con $\omega(E) \ge 4$.

### Verificación reproducible

- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0` (compilación serial `LEAN_NUM_THREADS=1`, `-j 1`, `EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0` errores, `0` advertencias, `0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]`).
- **Aritmética exacta:** verificado independientemente con SymPy (`TEOREMA_1552_SYMPY_OK`).

---

## English

### Scientific Overview

This self-contained package documents and formally verifies **Theorem #1552** of the MILO Master Index (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`, Section `8.159`, `FORMAL_N3/ProyeccionDosBloquesC1_y_Delta48C2_8_159.lean`, lines 288–419) within the strictly positive $3 \times 3$ magic square of squares problem ($9/9$, $+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, primitivity).

At Level 3 ($\omega(E) = 3$), for `#2–#5 SC` (`EqD:r`) in branch $c = 1$, the congruence $(g_1^2 + g_2^2) \equiv V W^2 \pmod 5$ with $5 \nmid W$ uniquely determines $k$:
- **Direct branch** ($g_1 = \pm k W$, $k \in \{1, 2\}$): $V \bmod 5 \in \{1, 2\} \implies k = 1$, and $V \bmod 5 \in \{3, 4\} \implies k = 2$.
- **Conjugate branch** ($|g_1 \pm g_2| = k W$, $k \in \{1, 3\}$): $V \bmod 5 \in \{1, 3\} \implies k = 1$, and $V \bmod 5 \in \{2, 4\} \implies k = 3$.
- **Crossed $\bmod\,5 \times \bmod\,32$ closure** (direct branch, $W > 0$, $W \equiv 1 \pmod{16}$, odd $g_1^2 + g_2^2$): $V \bmod 5 \in \{1, 2\} \implies (g_1^2 + g_2^2) \bmod 32 \notin \{13, 21, 29\}$, and $V \bmod 5 \in \{3, 4\} \implies 4 W^2 < g_1^2 + g_2^2$.

### Certified Results

1. **Pure Extract (`Teorema1552FiltrosMod5Mod32.lean`):** `filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159` verified in Lean 4.36.0 + Mathlib (`0 sorry`, no `native_decide`).
2. **Engine 1 (`clasificacion_exacta_mod32_directa_1552`):** complete $\bmod\,32$ residue classification: $\{1, 5, 17\}$ for $V \bmod 5 \in \{1, 2\}$ and $\{5, 13, 21, 29\}$ for $V \bmod 5 \in \{3, 4\}$.
3. **Engine 2 (`cierre_cota_4W2_y_prohibidos_1552`):** direct closure under $g_1^2 + g_2^2 \le 4 W^2$ (ruling out $V \bmod 5 \in \{3, 4\}$).
4. **Engine 3 (`cota_estricta_rama_conjugada_9W2_1552`):** conjugate-branch counterpart: $V \bmod 5 \in \{2, 4\}$ and odd $g_1^2 + g_2^2$ force $k = 3$ and $9 W^2 < 2 (g_1^2 + g_2^2)$.
5. **Engine 4 (`testigos_realizacion_y_necesidad_1552`):** constructive witnesses at $W = 17$ realizing $\{1, 5, 17\} \bmod 32$ and $k = 2$, plus necessity counterexamples at $W = 3$ and $W = 5$.
6. **Master Theorem (`teorema_1552_maestro`):** certified conjunction of Theorem `#1552` and its structural engines.

### Honest Scope

This package unconditionally certifies the $\bmod\,5$ filters, the $\bmod\,32$ direct-branch classification, and the strict bounds $4 W^2 < S$ and $9 W^2 < 2 S$ in `#2–#5 SC`. Cases with $V \bmod 5 = 0$ or residues $\{1, 5, 17\} \bmod 32$, global closure of $N_3$, and the general $9/9$ problem for $\omega(E) \ge 4$ remain open.

---

### Contenido del paquete (12 archivos exactos)

1. `Articulo_Cientifico_Teorema_1552.pdf`
2. `Articulo_Cientifico_Teorema_1552.tex`
3. `Demostracion_Completa_Teorema_1552.pdf`
4. `Demostracion_Completa_Teorema_1552.tex`
5. `README.md`
6. `Teorema1552FiltrosMod5Mod32.lean`
7. `Teorema1552FiltrosMod5Mod32Verificado.lean`
8. `VERIFICACION_FINAL_LEAN.txt`
9. `verificacion_lean_registro.txt`
10. `lakefile.lean`
11. `lake-manifest.json`
12. `lean-toolchain`

**Autor / Author:** Guillermo Antonio Rojas Avilés — Proyecto MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`).
