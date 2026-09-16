# Estado de la formalización

Actualización: 16 de septiembre de 2026. Rama: `codex/lean-baseline`.

## Cómo leer este registro y conservar la continuidad

Este archivo es ahora el resumen vigente y el registro de los bloques nuevos.
El contenido ANTERIOR COMPLETO de FORMALIZATION_STATUS.md se conserva, sin
ninguna modificación de sus bytes, en
[FORMALIZATION_HISTORY_PRE_SOLVER_CORRECTNESS.md](FORMALIZATION_HISTORY_PRE_SOLVER_CORRECTNESS.md).
Ambos corresponden al mismo blob histórico Git
`a4fc4348a9e608007ccb8fd48f7c5ab838f539b3` (159233 bytes).
No se han borrado commits ni resultados del historial.

Motivo de esta separación: la cabecera antigua seguía anunciando obligaciones
que sus propias secciones posteriores ya cerraban, y el último apartado no
incluía los dos commits siguientes de eliminación Büchi. El archivo histórico
debe leerse en secuencia; sus pendientes locales no describen por sí solos
el estado actual. Las referencias y líneas antiguas se conservan allí.

[THESIS_LEAN_FIDELITY_AUDIT.md](THESIS_LEAN_FIDELITY_AUDIT.md) conserva el cotejo
histórico y sus actualizaciones. No se ha repetido una auditoría integral ni
se ha reescrito el LaTeX en este bloque. La referencia documental recuperada
sigue siendo MAIN_REVISADO.tex: cuerpo con incorporaciones v0.27–v0.29 y
cabecera v0.26 desactualizada. Las menciones v0.19/v0.25 del historial son
las versiones de aquellos cotejos, no una identificación nueva del ZIP.
MAIN.tex y el PDF histórico no sustituyen al documento revisado.

## Resumen vigente

- **Compilación semántica ATL → ACG:** `compile_correct`,
  `compile_accepts_iff` y las equivalencias por ejecuciones, historia y
  estrategias posicionales están demostrados en sus alcances registrados.
  No se exige finitud de los estados CGS para esos resultados generales.
  La clausura declarativa y el transporte entre estados-fórmula e índices
  están cerrados; no deben reabrirse como pendientes de representación.
- **Constructor ejecutable:** `ATLExecutable` conecta entrada codificada,
  normalización, asignación por ocurrencias y emisión con la especificación.
  `compileTimed_linear` demuestra la cota `(12+4*k)*inputNodeCount` del
  coste abstracto instrumentado, bajo su modelo explícito. No verifica
  tiempos reales, coste en bits arbitrario ni el programa Python.
- **Solver finito de referencia:** terminación de la eliminación y victoria
  de Accept en lo conservado ya existían. El bloque documentado abajo añade
  victoria de Reject en TODO lo eliminado y la caracterización exacta de
  ambas regiones. La determinación posicional uniforme para `FiniteArena n`
  se deriva de esas pruebas, no se presupone.
- **Todavía pendiente:** refinamiento del atractor a cola/contadores y su
  coste; construcción efectiva de la arena finita ACG y enlace con el tipo
  del solver; composición ejecutable completa desde ATL y CGS finito hasta
  YES/NO. También sigue separado el tratamiento del material heredado fuera
  de las dependencias auditadas y la coordinación documental con la tesis.

Los resultados previos, commits, corridas CI y límites de cada etapa están en
el historial íntegro. El resumen no certifica literalmente todos los lemas
impresos, el Python, los experimentos, ATL* ni arenas Büchi infinitas arbitrarias.
Centraltheorem, eliminado por el autor, no se recupera; Centraltheorem2 sigue
siendo material histórico fuera del fundamento de las nuevas pruebas.

## Bloque anterior recuperado: eliminación y región conservada

Este bloque estaba en el código, pero faltaba al final del registro anterior.
Base de continuidad: `fca3c463a9d62b19b1e12e9822e448297d34e79c`.
La eliminación se introdujo en `da80438048299d6b4714e325854ec692fe98690c`;
el commit de base corrigió un paso booleano de `terminalCertificate`.
CI previa: [34965704103](https://github.com/david-arruga/ATL-LEAN/actions/runs/34965704103).
No se atribuye ese trabajo previo al nuevo bloque del 16 de septiembre.

`BuchiSolver.lean`, en la RAÍZ del repositorio, define `deficient`, `removal`
y `eliminate`. La recursión termina por disminución estricta de `K.card`.
Conserva totalidad interna y `RejectClosed`: ningún sucesor original de un
vértice de Reject dentro de K sale de K. `retained_invariants` caracteriza
la región terminal; `terminalCertificate` convierte su rango de atractor
en un certificado Büchi sobre la arena original. `retained_wins` proporciona
UNA estrategia posicional de Accept ganadora en toda la región conservada.
`retained_subset_winning` era una inclusión, no todavía igualdad de regiones.

## Nuevo bloque: Reject, regiones exactas y determinación finita

Archivo nuevo: `BuchiSolverCorrectness.lean`, también en la RAÍZ.
Importa `BuchiSolver`; no sustituye ni copia el algoritmo. `lakefile.toml`
lo incorpora como biblioteca y objetivo de `lake build`.

### Certificado y tratamiento de las salidas de subarena

`RejectCertificate G B K` certifica la región FUERA de K mediante un rango
natural. En vértices de Accept, TODOS los sucesores originales conservan
esa región y no aumentan el rango; en vértices de Reject existe un sucesor
original legal con esas propiedades. Desde un vértice en B el rango debe
disminuir estrictamente. `not_buchi_of_reject_rank` demuestra que esto
excluye infinitas visitas a B. `RejectCertificate.wins` construye una única
estrategia posicional legal globalmente y ganadora desde todo vértice certificado.
No se supone que el adversario acepte permanecer en una subarena.

`grow_reject_certificate` incorpora una capa real `removal G B K` al
certificado de las capas anteriores. Conserva los rangos antiguos fuera de K;
en la capa nueva usa M+1 más el rango local del atractor de Reject, donde M
acota los rangos antiguos. Dentro del conjunto deficiente se evita B y el
rango local es cero. Antes de alcanzarlo se usan las políticas de descenso
del atractor ya demostradas. Una arista de Accept que sale de K entra en la
región antigua con rango estrictamente menor. Así se tratan las aristas de
la arena ORIGINAL, no solamente las de la subarena inducida.

`eliminate_reject_certificate` sigue la recursión de `eliminate`, sin cambiar
el solver ni su resultado. Partiendo de K universal y certificado vacío,
`retained_reject_certificate` certifica exactamente su complemento.
`removed_wins` da UNA estrategia posicional de Reject ganadora desde TODOS
los vértices descartados.

### Teoremas finales comprobados

- `retained_iff_winning`: v pertenece a `retained G B` si y solo si pertenece
  a `WinningRegionAcc` del juego Büchi original.
- `not_retained_iff_reject_winning`: v queda fuera de `retained G B` si y solo
  si pertenece a `WinningRegionRej`.
- `solver_correct`: reúne ambas equivalencias para todo `FiniteArena n`,
  todo B y todo vértice. La terminación es la del algoritmo existente.
- `finite_buchi_positional_determinacy`: deriva estrategias posicionales
  uniformes para ambos jugadores, que cubren todos los vértices de esa
  representación finita. Incluye la arena vacía. No es una hipótesis usada
  para demostrar el solver ni un teorema sobre arenas infinitas generales.

### Verificación realmente ejecutada

Código añadido en `c0187495510d4de4b66840b064c26412d4a7b5cf`.
Commit de CÓDIGO Y CONFIGURACIÓN comprobado:
`dfd43d9d2bd0cf1764da3591487119a5d03fc79a`.

[GitHub Actions 35074233305](https://github.com/david-arruga/ATL-LEAN/actions/runs/35074233305),
trabajo `104722677095`: completado correctamente el 16 de septiembre de 2026.
Lean 4.33.1; Mathlib fijada en v4.33.1. El log registra
`Built BuchiSolverCorrectness (3.9s)` y
`Build completed successfully (754 jobs)`.
La primera compilación que incluyó el nuevo objetivo pasó sin correcciones
de las pruebas. Hubo reutilización de caché para dependencias y módulos
anteriores; no es una recompilación limpia desde cero de toda la biblioteca.

Se leyeron las ONCE salidas explícitas de `#print axioms` de:
`not_buchi_of_reject_rank`, `RejectCertificate.wins`, `deficient_rank_zero`,
`grow_reject_certificate`, `eliminate_reject_certificate`,
`retained_reject_certificate`, `removed_wins`, `retained_iff_winning`,
`not_retained_iff_reject_winning`, `solver_correct` y
`finite_buchi_positional_determinacy`.
Todas muestran exclusivamente `[propext, Classical.choice, Quot.sound]`.
No aparecen `sorryAx` ni axiomas matemáticos propios/heredados en esas
DEPENDENCIAS. No se han introducido pruebas `sorry` ni axiomas nuevos.

La auditoría descrita son esas consultas concretas durante `lake build`:
NO se ejecutó la acción separada `axiom-audit`, ni verificadores externos
Leanchecker/Nanoda, ni `lake test` o `lake lint` independientes. Persisten
advertencias de estilo de otros módulos; el log no emite advertencias para
el nuevo módulo. La generación de documentación de main se omitió.

El commit documental que contiene este registro no cambia el código ni la
configuración comprobados. Se marca `[skip ci]`; no se le atribuye una nueva
compilación independiente. El SHA comprobado es el indicado arriba.

### Límites, conservación y siguiente paso

La existencia de rangos y estrategias usa elección clásica. No se ha añadido
un extractor ejecutable de estrategias, una implementación con cola, una
prueba de coste del solver ni un certificado del backend de Lean.
No se ha formalizado en este bloque la composición completa del model checker.

`BuchiSolver.lean` y los demás módulos previos permanecen intactos. Solo se
añade el módulo de corrección y su objetivo de compilación, junto al registro
de continuidad. `main` no se modifica. No se modifica ni ejecuta Python; no
se modifica MAIN_REVISADO.tex ni el ZIP original y no se entrega una revisión
LaTeX nueva. El código y estos registros quedan guardados en GitHub, no solo
en un entorno temporal.

Siguiente frente propuesto: refinar el atractor a una implementación con cola
y contadores, demostrar equivalencia con el atractor de referencia y fijar
su modelo de coste. Después, arena finita ejecutable ACG y composición con el
compilador y el solver. No reabrir la victoria de Reject ni la igualdad de
regiones como obligaciones pendientes de este solver de referencia.
