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
Los apartados de siguientes pasos de cada bloque describen su cierre histórico;
el resumen vigente y el último bloque distinguen lo ya resuelto después.

[THESIS_LEAN_FIDELITY_AUDIT.md](THESIS_LEAN_FIDELITY_AUDIT_AUDIT.md) conserva el cotejo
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
  de Accept en lo conservado ya existían. El bloque de corrección documentado
  abajo añade victoria de Reject en TODO lo eliminado y la caracterización
  exacta de ambas regiones. La determinación posicional uniforme para
  `FiniteArena n` se deriva de esas pruebas, no se presupone.
- **Atractor FIFO y contadores:** núcleo ejecutable con tablas indexadas e
  igualdad con el atractor de referencia en toda subarena total.
  `Worklist.attractorQueue_correct` y `Worklist.attractorQueue_drains` cierran
  la igualdad y el vaciado. El adaptador por pares `prepare` se conserva.
- **Preparación por adyacencias:** `prepareAdjacency_realizes` demuestra
  el contrato de las tablas obtenidas de listas explícitas y máscara indexada;
  `attractorAdjacency_correct` conecta esta entrada con el atractor de referencia.
  `AdjacencyCost.prepareAdjacencyTimed_value` prueba borrado de instrumentación y
  `prepareAdjacencyTimed_linear` la cota ABSTRACTA `2 + 10*n + 11*edgeCount a`
  SOLO para preparar tablas. No es una cota del atractor completo ni del backend.
- **Atractor indexado completo:** `attractorMask_correct` y
  `attractorMask_drains` conectan objetivos/salida booleanos con la referencia
  y el vaciado. `QueueCost.attractorMaskTimed_value` demuestra borrado de
  instrumentación; `attractorMaskTimed_spec` reúne corrección y cota ABSTRACTA
  `20 + 40*n + 41*edgeCount a`, incluyendo preparación, inicialización,
  recorrido FIFO amortizado y devolución de marcas indexadas. No se consulta
  pertenencia a Finsets en esta ruta ejecutable. No es una cota del backend
  ni se atribuye retroactivamente a los adaptadores antiguos con Finsets.
- **Solver Büchi indexado completo:** `Indexed.solveMask_correct` demuestra
  igualdad con la región del solver de referencia; `solveMask_regions`
  caracteriza los bits true/false como victoria de Accept/Reject en la arena
  original. `eliminateMask_spec` y `solveMask_finishes` justifican el presupuesto
  de n+1 rondas y la condición terminal, preservando totalidad y RejectClosed.
  `Indexed.Cost.solveMaskTimed_value` prueba borrado de instrumentación;
  `solveMaskTimed_bound` incluye TODOS los atractores y operaciones entre rondas:
  `n + 5 + (n+1)*(60 + 100*n + 82*m)`, con m = edgeCount a.
  `solveMaskTimed_nm` da la cota ABSTRACTA `600*(n*m)` para n>0; la cota general
  cubre también n=0. No es tiempo del backend ni certificación de Python.
- **Primera pieza de la arena finita: soportes y transiciones:**
  `ACGMinimalSupports.mem_minimalSupports_iff` demuestra que la enumeración
  devuelve TODOS y SOLO los soportes mínimos de una transición positiva.
  `ACGExecutableTransition.evaluate_correct` y `programSupports_coverage`
  conectan la evaluación ejecutable con las transiciones del compilador existente.
  La decodificación de las coaliciones booleanas es inyectiva por prueba;
  `programSupports_bounds` acota cada transición emitida por dos soportes,
  cada uno con hasta dos átomos. Son cotas de TAMAÑO LOCAL, no de tiempo.
  Esto no construye todavía la arena completa ni transporta estrategias globales.
- **Todavía pendiente:** movimientos estratégicos, vértices etiquetados,
  propietarios, aristas, condición Büchi e indexación de la arena finita ACG;
  enlace con la entrada indexada del solver y justificación global de esa
  representación; composición ejecutable desde ATL y CGS finito hasta YES/NO,
  y coste de construir la arena. La equivalencia semántica ejecuciones/juego
  ya establecida no se reabre por ese enlace. También siguen separados la
  extracción ejecutable de estrategias, el tratamiento del material heredado
  fuera de las dependencias auditadas y la coordinación documental con la tesis.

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

## Bloque verificado: Reject, regiones exactas y determinación finita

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

El commit documental de cierre de este bloque fue
`149ea155ea45d6548ba2e18458e2777bfc51ab95`, marcado `[skip ci]`.
No cambió el código ni la configuración comprobados; no se le atribuye una
nueva compilación independiente. El SHA comprobado es el indicado arriba.

### Límites, conservación y siguiente paso de aquel bloque

La existencia de rangos y estrategias usa elección clásica. En aquel bloque
no se añadió un extractor ejecutable de estrategias, una implementación con
cola, una prueba de coste del solver ni un certificado del backend de Lean.
Tampoco se formalizó la composición completa del model checker.

`BuchiSolver.lean` y los demás módulos previos permanecieron intactos. Solo se
añadió el módulo de corrección y su objetivo de compilación, junto al registro
de continuidad. `main` no se modificó. No se modificó ni ejecutó Python; no
se modificó MAIN_REVISADO.tex ni el ZIP original y no se entregó una revisión
LaTeX nueva. El código y esos registros quedaron guardados en GitHub, no solo
en un entorno temporal.

El siguiente frente propuesto entonces fue refinar el atractor a cola y
contadores, demostrar equivalencia y fijar su modelo de coste. El bloque
siguiente resuelve la parte funcional; preparación eficiente y coste siguen
pendientes. No se reabre la corrección de las regiones del solver de referencia.

## Bloque verificado: atractor FIFO con contadores y equivalencia funcional

Base: `149ea155ea45d6548ba2e18458e2777bfc51ab95`.
Nuevos archivos en la RAÍZ: `BuchiAttractorQueue.lean` y
`BuchiAttractorQueueCorrectness.lean`. Ambos se incluyen expresamente en
`lakefile.toml`, sin retirar ninguno de los objetivos anteriores.
Los nombres de los objetos están en `BuchiSolver.Worklist`.

### Programa ejecutable y contrato de las tablas

`Queue` implementa FIFO con dos listas; `push`, `pushList` y `pop` están
conectados por teoremas a su lista lógica `view`. `Data` almacena propietarios,
listas de predecesores sin duplicados y grados locales en vectores indexados.
`State` almacena marcas booleanas, contadores naturales y cola.

`Data.Realizes` fija la correspondencia de esas tablas con G y K: los
predecesores son EXACTAMENTE las aristas con ambos extremos en K y el grado
cuenta `G.succ v ∩ K`. `prepare_realizes` demuestra ese contrato para el
adaptador concreto `prepare`; no se asume su corrección sin demostrarla.

`advance` decrementa los contadores de la lista de predecesores del vértice
extraído. Comparte la tabla resultante con el filtro que selecciona nuevos
vértices: propietario i o contador cero, siempre que aún no estén marcados.
Después los marca y encola. No consulta el atractor de referencia en el bucle,
ni recalcula cardinalidades de conjuntos de sucesores en cada iteración.

Referencia escrita consultada: MAIN_REVISADO, `alg:attractor-worklist` y
`lem:attractor-worklist` de v0.29. Diferencia operativa explícita: el núcleo
actual decrementa TAMBIÉN los contadores de vértices ya marcados y de los
propios del jugador. Son actualizaciones adicionales sin efecto sobre qué
vértices nuevos se seleccionan. Se recorre la lista para decrementar y para
filtrar; no se afirma identidad instrucción por instrucción con el pseudocódigo.
La prueba mantiene por ello la correspondencia de contadores para TODO K,
no solo para vértices adversarios sin marcar. No hay reencolado de marcados.

### Invariantes, terminación y teoremas cerrados

`Inv` utiliza un conjunto P de vértices ya PROCESADOS, solo como dato de la
prueba; P no está almacenado ni se calcula en el programa ejecutable.
La cola contiene exactamente los marcados fuera de P, sin duplicados.
Para todo v en K, el contador vale `card ((G.succ v ∩ K) \ P)`.
No se confunden sucesores encolados con sucesores ya procesados.

`initial_inv`, `countsAfter_spec` y `advance_inv` demuestran inicialización,
actualización exacta de contadores y preservación del invariante completo.
Además se conserva inclusión de marcados en el atractor de referencia y
las condiciones de cierre correspondientes a ambos propietarios.
`finished_correct` demuestra que, al vaciarse la cola, su resultado contiene
el objetivo y es cerrado por predecesores; la minimalidad de la referencia
y la inclusión anterior dan IGUALDAD, no solo una dirección.

`run` es una recursión ejecutable con límite natural. `run_spec` demuestra
que disponer de `n - P.card` iteraciones basta para vaciar la cola Y devolver
el atractor. Cada extracción procesa un vértice nuevo. Por tanto, iniciar
con n iteraciones no corta trabajo pendiente: esa suficiencia está probada,
no es una selección experimental de un límite grande.

- `attractorPrepared_correct`: igualdad con la referencia para CUALQUIER
  tabla que cumpla `Data.Realizes`, con `TotalOn G K` y U incluido en K.
- `attractorQueue_correct`: para todo `FiniteArena n`, K, jugador i y U,
  bajo `TotalOn G K`, `attractorQueue G K i U = attractor G K i U`.
  U puede contener puntos fuera de K: ambos procedimientos usan U ∩ K.
- `attractorQueue_drains`: la ejecución del adaptador termina con cola vacía.

El requisito de totalidad de K es el del algoritmo escrito; no se ha
impuesto que K sea toda la arena, no vacío o cerrado por todas las aristas
originales. No se afirma la igualdad de esta versión de cola en subconjuntos
NO totales, para los que la referencia también tiene una definición matemática.

### Comprobaciones ejecutadas y versiones

Núcleo introducido en `8cda8b611a1b845ff3bf0cac26755e3dcbcc78c1`;
CI del núcleo `35077729080` completada correctamente.
La primera compilación con la prueba global, commit
`8c1317461cdfd18db415cc74962ba8441560e584`, run `35078151430`, detectó dos
problemas de elaboración: transporte de la igualdad de intersecciones en
un argumento con prueba dependiente y campo de totalidad del ejemplo vacío.
Se corrigieron sin cambiar el algoritmo ni los enunciados. No se presentó
esa compilación fallida como verificación de la equivalencia global.

Commit final de CÓDIGO Y CONFIGURACIÓN comprobado:
`d781a674b1c3e3d11519e4f1b8253d7e670d5386`.
[GitHub Actions 35078896657](https://github.com/david-arruga/ATL-LEAN/actions/runs/35078896657),
trabajo `104737824049`: resultado `success`, 16 de septiembre de 2026.
Lean 4.33.1 y Mathlib v4.33.1. El log incluye
`Built BuchiAttractorQueueCorrectness (8.6s)` y
`Build completed successfully (758 jobs)`.
El núcleo y los módulos previos reutilizan caché; no es un build limpio desde cero.

Se comprobaron OCHO regresiones `example ... := by decide` dentro del módulo:
elección existencial frente a universal, necesidad de ambos sucesores,
exclusión de una arista que sale de K al contar sucesores, objetivos fuera
de K, propagación por una cadena, objetivo vacío y arena vacía.
Estas son comprobaciones concretas en Lean, adicionales al teorema universal;
no son experimentos Python ni sustituyen la demostración general.

Se leyeron DOCE consultas explícitas `#print axioms`: `prepare_realizes`,
`decrementMany_get`, `markMany_get`, `advance_marked`, `initial_inv`,
`countsAfter_spec`, `advance_inv`, `finished_correct`, `run_spec`,
`attractorPrepared_correct`, `attractorQueue_correct`, `attractorQueue_drains`.
`markMany_get` solo muestra `propext` y `Quot.sound`; las otras once muestran
`propext`, `Classical.choice` y `Quot.sound`. Ninguna de estas dependencias
finales contiene `sorryAx` ni axiomas matemáticos propios/heredados.
No se han introducido pruebas `sorry`, axiomas nuevos o hipótesis que
supongan el resultado del algoritmo.

Persisten dos advertencias menores en el núcleo sobre un argumento `simp`
no utilizado, además de las advertencias anteriores del repositorio.
No hay errores en el build final. La comprobación axiomática descrita son
las consultas explícitas: no se ejecutaron la acción separada `axiom-audit`,
verificadores externos, ni `lake test`/`lake lint` independientes.
No se generó documentación pública: ese paso sigue reservado a main.

### Límite de eficiencia y punto de continuidad de aquel bloque

La EQUIVALENCIA FUNCIONAL del atractor con cola queda cerrada. No se afirma
que el adaptador completo ya tenga coste lineal: `prepare` escanea pares de
vértices para construir las tablas. Esa rutina necesita refinamiento real,
no únicamente añadir una prueba de tiempo a código ya eficiente.
El contrato genérico `Data.Realizes` permite verificar una preparación por
adyacencias sin repetir las pruebas del núcleo.

Quedan por instrumentar y justificar el coste de preparación, inicialización,
operaciones de cola/tablas y extracción de la salida, incluidos sus supuestos
de representación. Tener vectores y FIFO no certifica por sí solo el tiempo
del backend, los costes de copias o una cota en bits.

No se han sustituido todavía las llamadas de `BuchiSolver.eliminate` por el
atractor nuevo: la integración y transferencia a la eliminación son el
siguiente nivel del refinamiento. Tampoco se ha construido aquí la arena
finita efectiva ACG ni compuesto el model checker completo.

Siguiente paso concreto propuesto: preparación de predecesores y grados
mediante adyacencias con contrato `Data.Realizes`; después instrumentación
y coste explícito, e integración del atractor en la eliminación ya verificada.
No reabrir `attractorQueue_correct` ni el vaciado de la cola como pendientes.

Los dos archivos nuevos, sus objetivos de compilación y este registro quedan
guardados en GitHub, rama `codex/lean-baseline`. `BuchiSolver.lean`,
`BuchiSolverCorrectness.lean`, main, Python, MAIN_REVISADO y ZIP original
permanecen intactos. No se ejecuta Python ni se entrega una revisión LaTeX.
El cierre documental se marca `[skip ci]`: no altera el código/configuración
verificados ni se le atribuye una compilación independiente posterior.

## Bloque verificado: preparación por adyacencias y coste abstracto

Base: `692c7299659f3740e3f2d31ac764f4a24b0e1cf3`, cierre documental del bloque FIFO.
Archivos nuevos en la RAÍZ: `BuchiAttractorAdjacency.lean` y
`BuchiAttractorAdjacencyCost.lean`, ambos añadidos a `lakefile.toml` como
bibliotecas y objetivos. No se retira ningún objetivo anterior.
Este bloque resuelve la preparación por adyacencias anunciada arriba, junto
con SU coste abstracto; no el coste de todo el atractor ni del solver.

### Representación explícita y contrato demostrado

`Adjacency n` contiene vectores de propietarios y listas de sucesores,
sin duplicados y con totalidad de la arena original. Estos campos de prueba
son el contrato de entrada, no hipótesis de victoria ni de corrección del
resultado. `Adjacency.toArena` interpreta esos datos como `FiniteArena n`.
La pertenencia a K se recibe en una máscara booleana indexada `active`;
`maskSet active` es su interpretación matemática.

`localTargets` filtra una lista de sucesores mediante consultas a la máscara.
`predecessorRows` recorre fuentes y `scatterPred` inserta cada fuente activa
en las listas de sus destinos activos. No se buscan aristas enumerando pares
de vértices. Los propietarios se conservan y los grados se calculan recorriendo
las filas. Los bucles de preparación no consultan pertenencia a Finsets.

Detalle del contrato conservado: solo aristas con AMBOS extremos en K aparecen
en las listas de predecesores, pero el grado de CUALQUIER fuente v, también
fuera de K, es `card (a.toArena.succ v ∩ K)`. Por eso el cálculo de grados
recorre también filas de fuentes excluidas. La cota usa las aristas originales,
no solo las de la subarena inducida.

`scatterPred_get` caracteriza las actualizaciones de cada lista destino.
`predecessorRows_get` caracteriza sus contenidos exactos y el orden de fuentes.
`prepareAdjacency_realizes` prueba `Data.Realizes` para las tablas producidas,
incluidas ausencia de duplicados, aristas exactas y grados correctos.
Esta preparación y su contrato valen para CUALQUIER máscara, sin exigir
que la subarena sea total. La recursión estructural termina también para n=0.

`attractorAdjacency_correct` conecta la preparación nueva con el núcleo FIFO
YA verificado. Para el atractor se conserva el requisito `TotalOn` de K y
el tratamiento de objetivos fuera de K mediante intersección. Se obtiene
igualdad con `attractor a.toArena K i U`. No se repite la prueba del bucle ni
se supone que las tablas ya satisfagan el contrato sin demostrarlo.
El viejo `prepare` por pares queda intacto como referencia; sus costes NO se
transforman retroactivamente en lineales. La eliminación todavía no llama
al nuevo punto de entrada.

### Instrumentación y cota realmente formalizadas

`BuchiAttractorAdjacencyCost.lean`, namespace
`BuchiSolver.Worklist.AdjacencyCost`, define recorridos instrumentados para
filtrar destinos, repartir fuentes, preparar predecesores y calcular grados.
Se demuestra que borrar el componente de coste devuelve los mismos valores
que los recorridos de producción, culminando en `prepareAdjacencyTimed_value`.
`prepareAdjacencyTimed_realizes` conserva el contrato de las tablas resultantes.

`prepareAdjacencyTimed_linear` demuestra, para cualquier máscara:

    (prepareAdjacencyTimed a active).2 ≤ 2 + 10*n + 11*edgeCount a

`edgeCount a` es la suma de longitudes de las listas de sucesores de TODA la
entrada. La cota es lineal en vértices y entradas de adyacencia bajo el modelo
ABSTRACTO definido: lectura/escritura de vector indexado, casos/constructores
de listas y aritmética natural unitarios. La preparación incluye inicialización
de listas destino, recorrido de fuentes, filtrado, inserciones y grados.
No se obtiene la cota ajustando una curva experimental ni asignando sin más
un coste final al resultado: se prueban las recurrencias de esos recorridos.

Los datos de adyacencia y la máscara YA son entradas disponibles. No se cobra
su construcción desde un parser, desde Finsets arbitrarios o desde un ACG.
No se certifica el tiempo del backend Lean, copias por conteo de referencias,
asignación física de memoria, pila, GC, ni aritmética en bits. La sobrecarga
del programa de instrumentación, incluido el cálculo de sus propios contadores,
no es el tiempo que el número instrumentado pretende medir.
Tampoco se incluyen inicialización FIFO/marcas de objetivos, tratamiento de
la salida, el recorrido completo de la cola o las iteraciones del solver.

### Versiones y comprobaciones ejecutadas

Preparación introducida en `b0f95745222dc362f550c0cce0fc3ea78f645ddb`;
instrumentación en `7b74f1749f20612a0155cff143966d0c9367dd59`.
Las CI `35082991674` y `35083299113` terminaron con fallo y NO se consideran
verificaciones. Se leyó el primer log: una simplificación de pertenencia a
`localTargets` impedía cerrar las dos ramas de `predecessorRows_get`.
El commit siguiente corrigió exclusivamente esa prueba y limpió argumentos
de simplificación, sin cambiar algoritmo, enunciados ni hipótesis.

Commit de CÓDIGO Y CONFIGURACIÓN finalmente comprobado:
`3cd4e4efacad87c2ba67aa82e4e50b169fb4cf41`.
[GitHub Actions 35083523400](https://github.com/david-arruga/ATL-LEAN/actions/runs/35083523400),
trabajo `104752869024`: resultado `success`, 16 de septiembre de 2026.
Lean 4.33.1, Mathlib v4.33.1. Se leyó el log completo, que registra:
`Built BuchiAttractorAdjacency (10s)`,
`Built BuchiAttractorAdjacencyCost (2.5s)` y
`Build completed successfully (762 jobs)`.
Los módulos anteriores reutilizan caché; los dos módulos nuevos se construyen
en esa ejecución. No se afirma un build limpio de todas las dependencias.

Se comprobaron TRECE regresiones `example ... := by decide`: nueve de tablas
y atractor (fuentes/destinos excluidos, grados fuera de K, propietarios,
objetivos fuera de K, máscara vacía y arena vacía), y cuatro de costes/dimensión
(valores instrumentados 61 y 87, cinco entradas de adyacencia, coste 2 en vacío).
Son comprobaciones concretas adicionales a los teoremas generales, no pruebas
experimentales Python ni mediciones de tiempo real.

Se leyeron QUINCE consultas explícitas de `#print axioms`:
`scatterPred_get`, `predecessorRows_get`, `prepareAdjacency_realizes`,
`attractorAdjacency_correct`, `filterTimed_value`, `filterTimed_bounds`,
`scatterTimed_value`, `scatterTimed_cost`, `predecessorRowsTimed_value`,
`predecessorRowsTimed_bound`, `degreeInfo_value`, `degreeWork_bound`,
`prepareAdjacencyTimed_value`, `prepareAdjacencyTimed_linear` y
`prepareAdjacencyTimed_realizes`.
Todas sus dependencias están incluidas en
`[propext, Classical.choice, Quot.sound]`; seis de las consultas del módulo
de coste no requieren `Classical.choice`. No hay `sorryAx` ni axiomas
matemáticos propios/heredados en estas dependencias finales.
No se ha introducido `sorry` ni ningún axioma nuevo.

No hay errores ni advertencias en los dos módulos nuevos en el log final.
Se mantienen las advertencias de estilo de módulos previos. No se ejecutan
`lake test`, `lake lint`, la acción separada `axiom-audit` ni verificadores
externos; la auditoría declarada corresponde a las quince consultas anteriores.
La generación de documentación pública se omite según el workflow existente.

### Límites, conservación y siguiente paso de aquel bloque

Quedan cerrados el contrato de preparación por adyacencias, la igualdad del
atractor con esta entrada y la cota abstracta de PREPARACIÓN. No reabrir esos
resultados como pendientes generales ni declarar coste lineal de la antigua
función `prepare` por pares.

Siguiente bloque propuesto: revisar/refinar la inicialización con objetivos
indexados y la representación de salida, e instrumentar el núcleo FIFO con
su coste amortizado y los recorridos de predecesores. La inicialización actual
`initial` y `vertices U` consultan pertenencia a U como Finset; sus costes no
pueden suponerse unitarios por tener vectores en otra parte del programa.
Después, integrar el atractor refinado en la eliminación, transferir la
corrección y justificar el coste del solver. Más adelante, arena finita
efectiva ACG y composición completa hasta YES/NO.

Solo se añaden los dos módulos y sus objetivos de compilación, y se actualiza
este registro conservando los bloques anteriores. `BuchiSolver.lean`,
`BuchiSolverCorrectness.lean`, `BuchiAttractorQueue.lean`,
`BuchiAttractorQueueCorrectness.lean`, main, Python, MAIN_REVISADO y ZIP
original permanecen intactos. No se ejecutan pruebas/experimentos del proyecto
Python ni se entrega una revisión LaTeX. Código y registro quedan guardados
en GitHub, rama `codex/lean-baseline`, no solo temporalmente.
El commit documental se marca `[skip ci]`: no modifica código/configuración
verificados ni se le atribuye una compilación independiente posterior.

## Nuevo bloque: interfaz indexada y coste amortizado del atractor completo

Base: `fd2c6fe2660c959cdde2c0f5cae68ff469bab567`.
Archivos nuevos en la RAÍZ: `BuchiAttractorIndexed.lean`,
`BuchiAttractorQueueCost.lean` y `BuchiAttractorCost.lean`.
Los tres están incluidos expresamente como bibliotecas y objetivos de
`lake build`, sin retirar objetivos anteriores. Se conserva todo el código
previo; el desarrollo añade una ruta indexada, no cambia los adaptadores antiguos.

### Inicialización, salida y correspondencia funcional

`maskAnd` intersecta máscaras con lecturas booleanas indexadas.
`maskVertices` enumera los índices seleccionados por una máscara, sin consultar
pertenencia a un Finset. `initialMask` toma las marcas y grados ya disponibles
y construye la cola inicial. `initialMask_eq` identifica esta inicialización
con la anterior en la especificación; no introduce Finsets en la ejecución.

`attractorMask a active target i` prepara las tablas por adyacencias, ejecuta
el núcleo FIFO desde los objetivos intersectados con active y devuelve el
vector de marcas. La ruta de producción no llama a `maskSet`, `toArena` ni
consultas de pertenencia a Finsets. La salida reutiliza las marcas calculadas;
no se construye un Finset para luego volver a convertirlo a un vector.

`attractorMask_correct` demuestra:

    maskSet (attractorMask a active target i)
      = attractor a.toArena (maskSet active) i (maskSet target)

El requisito sigue siendo `TotalOn a.toArena (maskSet active)`; no se exige
más que en el bloque FIFO. Se admiten objetivos externos a K, máscara vacía
y arena vacía. `attractorMask_drains` transfiere la prueba de vaciado al nuevo
punto de entrada. El límite n de extracciones no trunca trabajo pendiente.

### Instrumentación de operaciones y amortización

En `BuchiSolver.Worklist.QueueCost`, `reverseTimed`, `popTimed`,
`decrementTimed`, `markTimed`, `selectTimed`, `pushListTimed`, `advanceTimed`
y `runTimed` siguen las operaciones y estados del núcleo ya existente.
Se demuestra el borrado del componente de coste, incluido `runTimed_value`.
No se instrumenta otro algoritmo que consulte el atractor de referencia.

Las inversiones de la lista trasera se cobran por su longitud. El potencial
`2 * rear.length` paga esas inversiones en `popTimed_potential`; no se supone
que cada extracción tenga coste constante en el peor caso. El coste de
encolar y el potencial que añade se incluyen en `advanceTimed_potential`.

`pendingMass d P` suma las longitudes de listas de predecesores todavía no
procesadas. Es un dato de la PRUEBA, no un recorrido que ejecute el programa.
El invariante anterior demuestra que cada cabeza extraída es nueva en P;
`pendingMass_insert` descuenta exactamente la fila que se acaba de recorrer.
`prepareAdjacency_mass` acota la masa total de predecesores por `edgeCount a`.
No se da por supuesto el límite de aristas: se demuestra para el constructor
concreto mediante las actualizaciones de sus listas destino.

`runTimed_bound` combina estos argumentos, para cualquier estado con `Inv`:

    coste ≤ 5 + 20*(n - P.card) + 30*pendingMass d P + 2*rear.length

La inicialización tiene P vacío y lista trasera vacía. La cota del recorrido
queda así lineal en n y en la masa de listas de predecesores.

### Resultado compuesto y alcance del coste

`maskAndTimed` incluye el recorrido de las n celdas; `initialMaskTimed`
cuenta enumeración de índices y filtrado por máscara. `attractorMaskTimed`
compone preparación, intersección de objetivos, inicialización, recorrido
amortizado y proyección del vector de salida.

`attractorMaskTimed_value` demuestra que borrar la instrumentación devuelve
EXACTAMENTE `attractorMask`. `attractorMaskTimed_linear` establece:

    (attractorMaskTimed a active target i).2
      ≤ 20 + 40*n + 41*AdjacencyCost.edgeCount a

`attractorMaskTimed_spec` reúne corrección del valor y esa cota para la MISMA
llamada, bajo totalidad de la subarena. n es el número de vértices de entrada;
m = edgeCount a cuenta todas las entradas de adyacencia originales, no solo
las aristas inducidas por active. Es una cota conservadora de trabajo abstracto,
no un número de instrucciones de máquina ni una constante óptima.

El modelo asigna presupuestos explícitos a lecturas/escrituras indexadas,
casos y constructores de listas, aritmética natural y recorridos de celdas.
Los costes de los propios contadores de instrumentación no son el trabajo
medido. La cota no verifica el backend de Lean, copias por compartición de
vectores, asignación física de memoria, pila, GC ni complejidad en bits.
Se parte de adyacencias y máscaras ya disponibles; no incluye su construcción
desde un parser, Finsets arbitrarios o un ACG. La conversión de la salida a
Finset NO forma parte de esta interfaz y no recibe una cota por este teorema.
No se atribuye esta cota a `prepare`, `initial` o a los adaptadores antiguos.
Tampoco se incluye todavía la repetición de atractores en la eliminación Büchi.

### Versiones y comprobaciones realmente ejecutadas

Interfaz e instrumentación introducidas en
`92b4260fcc1cced9467abec8602bb1d7e4cef3e4`;
composición amortizada en `e06fb82cb75248743ac8ed2b562573f85af2edba`.
Las correcciones posteriores fueron exclusivamente de pruebas y tácticas,
sin cambiar algoritmos, enunciados ni hipótesis.

Se leyeron los logs fallidos de `35085482770` (trabajo `104759175394`) y
`35085842118` (trabajo `104760332841`). El primero detectó normalizaciones
pendientes de opciones, booleanos y aritmética en pruebas auxiliares FIFO;
el segundo una suma puntual de longitudes y dos tácticas de regresión.
Se corrigieron en `961c09f7003973e77e71272138cb6a667d58b409` y
`99a4ab69c2634659940eb6fc493a9f14d8a1f460`, respectivamente.
Los logs con errores de elaboración NO se consideran verificaciones globales.

Commit de CÓDIGO Y CONFIGURACIÓN finalmente comprobado:
`99a4ab69c2634659940eb6fc493a9f14d8a1f460`.
[GitHub Actions 35086343751](https://github.com/david-arruga/ATL-LEAN/actions/runs/35086343751),
trabajo `104761944223`: `completed`, `success`, 16 de septiembre de 2026.
Se leyó el log completo con Lean 4.33.1 y Mathlib v4.33.1. Registra:
`Built BuchiAttractorIndexed (3.5s)`,
`Built BuchiAttractorQueueCost (3.3s)`,
`Built BuchiAttractorCost (2.5s)` y
`Build completed successfully (774 jobs)`.
Los tres módulos nuevos se construyeron en esa ejecución; los anteriores
reutilizaron caché. No es una reconstrucción limpia de todas las dependencias.

Se comprobaron DOCE regresiones: seis de interfaz indexada y seis de coste,
resultado instrumentado e inversión FIFO. Incluyen ambos jugadores, objetivos
fuera de K, subarena parcial, objetivos/máscaras vacíos y n=0. Diez usan
`by decide` directamente; una usa el teorema de borrado seguido de `decide`;
la igualdad del resultado de una extracción con inversión usa `rfl`.
Estas comprobaciones concretas no sustituyen a los teoremas universales ni
son mediciones de tiempo real o experimentos Python.

Se leyeron VEINTIOCHO consultas explícitas `#print axioms` de los tres módulos:

- Interfaz: `maskVertices_eq`, `initialMask_eq`, `attractorMask_correct`,
  `attractorMask_drains`.
- Operaciones FIFO: `reverseTimed_value`, `reverseTimed_cost`, `popTimed_value`,
  `popTimed_potential`, `decrementTimed_value`, `markTimed_value`,
  `selectTimed_value`, `selectTimed_bounds`, `pushListTimed_value`,
  `advanceTimed_value`, `advanceTimed_potential`, `runTimed_value`.
- Composición: `pendingMass_insert`, `bucketMass_set`, `scatterPred_mass`,
  `predecessorRows_mass`, `prepareAdjacency_mass`, `runTimed_bound`,
  `runMaskTimed_bound`, `initialMaskTimed_value`, `initialMaskTimed_bound`,
  `attractorMaskTimed_value`, `attractorMaskTimed_linear`, `attractorMaskTimed_spec`.

Todas sus dependencias están incluidas en
`[propext, Classical.choice, Quot.sound]`; algunas requieren solo un subconjunto.
No aparece `sorryAx` ni ningún axioma matemático propio/heredado del proyecto
en estas dependencias finales. No se ha escrito `sorry`, introducido axiomas
ni supuesto la corrección o la cota final como hipótesis.

El log final tiene una advertencia menor en `BuchiAttractorQueueCost.lean`
sobre `<;>` innecesario. No hay errores; los otros dos módulos nuevos no
emiten advertencias. Persisten advertencias de estilo en módulos anteriores.
No se ejecutaron `lake test`, `lake lint`, la acción separada `axiom-audit`
ni verificadores externos. La auditoría descrita son las consultas explícitas.
No se generó documentación pública; docgen sigue reservado a main.

### Conservación y siguiente punto de continuidad

Quedan cerrados la interfaz indexada, el vaciado y la corrección de su valor,
la instrumentación con borrado probado y el coste amortizado ABSTRACTO del
atractor completo desde adyacencias y máscaras. No reabrirlos como pendientes
generales ni confundirlos con un certificado del tiempo de ejecución real.

El siguiente bloque es integrar `attractorMask` en una eliminación Büchi con
regiones indexadas, demostrar que calcula la misma región que el solver de
referencia y componer su coste. Deben preservarse la totalidad de cada subarena
y el tratamiento de ambas regiones; no basta con cambiar una llamada sin
justificar las operaciones de conjuntos y las iteraciones externas.
Después siguen la construcción efectiva de la arena finita ACG y la composición
completa ATL + CGS → YES/NO. Python y la coordinación documental LaTeX siguen
siendo líneas separadas, sin certificación implícita por estas pruebas Lean.

Solo se añaden los tres módulos y sus objetivos de compilación, y se actualiza
este registro conservando los bloques anteriores. Todos los módulos anteriores,
main, el repositorio Python, MAIN_REVISADO.tex y el ZIP original permanecen
intactos. No se han ejecutado pruebas o experimentos Python ni se entrega una
nueva revisión LaTeX. Código y registro quedan guardados en GitHub, rama
`codex/lean-baseline`, no solamente en un entorno temporal.
El cierre documental se marca `[skip ci]`: no altera código/configuración
comprobados ni se le atribuye otra compilación independiente posterior.

## Bloque verificado: solver Büchi indexado, regiones exactas y coste compuesto

Base: `609b8b5e3d93d976e1daba18c8098676781fed7d`, cierre documental del atractor.
Archivos nuevos en la RAÍZ: `BuchiSolverIndexed.lean` y
`BuchiSolverIndexedCost.lean`. Ambos se añaden a `lakefile.toml` como bibliotecas
y objetivos de `lake build`, sin retirar ninguno de los objetivos previos.
Este bloque cierra la integración y el coste anunciados al final del anterior.
No se sustituye ni modifica el solver de referencia o los módulos del atractor.

### Eliminación ejecutable con regiones indexadas

`BuchiSolver.Indexed` define `maskDiff`, `emptyScan`, `maskEmpty`, `removalMask`,
`eliminateMask` y `solveMask`. La entrada es `Adjacency n` y la máscara booleana
Büchi; la salida es la máscara ganadora. Las diferencias de regiones consultan
vectores por índice y el test de vacío se detiene al encontrar un bit true.
Finsets, `maskSet`, `toArena` y el solver de referencia aparecen en las PRUEBAS,
no como operaciones ejecutadas por esta ruta de producción.

`removalMask` llama al atractor FIFO verificado DOS veces en la subarena ACTUAL:
primero para Accept hacia B ∩ K; luego para Reject hacia K menos ese atractor.
`removalMask_correct` identifica exactamente la capa producida con `removal`.
`reducedMask_total` y `reducedMask_closed` transportan las pruebas existentes
de preservación de totalidad interna y de `RejectClosed`. No se supone que
la subarena se mantenga total sin probarlo ni se ignoran las aristas originales.

`eliminateMask` es recursivo sobre un presupuesto de rondas. La rama cero
está definida para cualquier entrada, pero el resultado no se da por correcto
para presupuestos insuficientes. `eliminateMask_spec`, bajo TotalOn,
RejectClosed y `card (maskSet active) < fuel`, demuestra SIMULTÁNEAMENTE:

- Igualdad exacta de la región obtenida con el valor de `BuchiSolver.eliminate`.
- La capa de eliminación calculada en la salida está vacía.

La inducción utiliza la disminución estricta de cardinalidad de cada capa
no vacía y la preservación de las dos propiedades. El lema auxiliar
`eliminate_value_congr` transporta el VALOR de la interfaz dependiente del
solver de referencia entre regiones iguales; no modifica sus pruebas.

`solveMask` comienza con todos los vértices y n+1 rondas. Ese presupuesto
permite hasta n reducciones y la comprobación terminal; su suficiencia se
deriva del teorema anterior, no de un ensayo con un límite grande.
La totalidad original de `Adjacency` proporciona las hipótesis iniciales;
no se añade al resultado global una obligación externa sobre cada iteración.
La arena vacía también está cubierta.

`solveMask_correct` demuestra:

    maskSet (solveMask a buchi) = retained a.toArena (maskSet buchi)

`solveMask_finishes` demuestra el test terminal de eliminación vacía.
`solveMask_regions` transporta `solver_correct` a cada bit de la salida:
true si y solo si Accept tiene estrategia posicional ganadora; false si y
solo si Reject la tiene, en el juego Büchi de la arena ORIGINAL.
No se presupone determinación ni se repite la prueba estratégica de las capas.
Las estrategias siguen siendo testigos matemáticos: no se añade aquí un
extractor ejecutable de políticas ganadoras.

### Instrumentación y coste del solver completo

`BuchiSolver.Indexed.Cost` instrumenta diferencias de máscaras, búsqueda de
vacío, capa de eliminación, recursión externa y punto de entrada. Los lemas
`removalMaskTimed_value`, `eliminateMaskTimed_value` y `solveMaskTimed_value`
demuestran que quitar el componente de coste devuelve el MISMO programa.
La instrumentación respeta la parada temprana, no recorre rondas artificiales.

Se cobra la preparación completa de CADA llamada al atractor; no se supone
reutilización gratuita de tablas entre ambas llamadas o entre rondas.
También se incluyen la intersección inicial del objetivo, diferencias de
regiones, enumeración para el test de vacío, máscara inicial universal,
control de la recursión y devolución de la máscara. No se convierte la salida
a Finset y no se atribuye a esa conversión una cota que no se ha demostrado.

Con m = `AdjacencyCost.edgeCount a`, las cotas verificadas son:

    removalMaskTimed:  coste ≤ 50 + 90*n + 82*m
    eliminateMaskTimed: coste ≤ 1 + fuel*(60 + 100*n + 82*m)
    solveMaskTimed:     coste ≤ n + 5 + (n+1)*(60 + 100*n + 82*m)

La cota recursiva exige totalidad de la subarena de entrada y utiliza
`reducedMask_total` para justificar TODAS las llamadas siguientes.
La cota global `solveMaskTimed_bound` cubre toda entrada `Adjacency n`,
incluida n=0. `vertices_le_edges` demuestra n ≤ m a partir de la totalidad
original y de las longitudes de las filas; no se añade como hipótesis.
Para n>0, `solveMaskTimed_nm` da el testigo explícito:

    (solveMaskTimed a buchi).2 ≤ 600*(n*m)

Así se cierra una cota O(n*m) ABSTRACTA para entradas no vacías, con un
tratamiento separado del coste constante en vacío por la cota general.
El coeficiente 600 es conservador; no se afirma que sea óptimo.
`solveMaskTimed_spec` reúne igualdad de región y cota global de la MISMA llamada.

n y m describen la entrada ORIGINAL, no una subarena inducida más pequeña.
El modelo es el de los bloques anteriores: operaciones indexadas, listas,
booleanos y aritmética natural con presupuestos unitarios explícitos.
Se parte de adyacencias y máscara Büchi ya disponibles. No incluye construirlas
desde ATL, ACG, CGS, parser o Finsets arbitrarios. No certifica el backend Lean,
copias por compartición, asignación física, pila, GC ni complejidad en bits.
La sobrecarga de los contadores instrumentados no es el trabajo que miden.
No se atribuyen estas cotas al solver de referencia ni al programa Python.

### Versiones y comprobaciones realmente ejecutadas

Implementación y equivalencia introducidas en
`23e5158993d1b1036c9bd05c14401ecc0cc6c450`;
instrumentación y composición de coste en
`bfa997b54a1df6b8fd37110941b350f7d4b49ca8`.
La primera CI `35087839175`, trabajo `104766790554`, falló en dos transportes
de igualdades en la interfaz dependiente de `eliminate`; se leyó su log.
La CI `35088103952` también consta fallida; no se leyó su log por separado.
`fb9d8527da91403fc06ed12cb9621818960ab7f4` corrigió esos transportes añadiendo
`eliminate_value_congr`, sin cambiar algoritmos, enunciados ni hipótesis.

La CI `35088252994`, trabajo `104768133582`, compiló correctamente el módulo
funcional, pero falló en el módulo de coste. Se leyó el log: una simplificación
expandía también coeficientes numéricos y desalineaba los productos para omega;
una comprobación concreta mediante decide no reducía suficientemente.
`32a4f68cd7ff0972d086ed211627bde94b601e82` normaliza solo el producto externo y
especializa el teorema general en esa comprobación. También simplifica una
prueba de borrado. No cambian el programa ni sus enunciados o hipótesis.
Las compilaciones fallidas NO son evidencia de verificación global.

Commit de CÓDIGO Y CONFIGURACIÓN finalmente comprobado:
`32a4f68cd7ff0972d086ed211627bde94b601e82`.
[GitHub Actions 35088692760](https://github.com/david-arruga/ATL-LEAN/actions/runs/35088692760),
trabajo `104769562825`: `completed`, `success`, 16 de septiembre de 2026.
Se leyó el log completo, con Lean 4.33.1 y Mathlib v4.33.1:
`Built BuchiSolverIndexed (10s)`,
`Built BuchiSolverIndexedCost (3.3s)` y
`Build completed successfully (778 jobs)`.
Ambos módulos nuevos se construyen; los previos reutilizan caché.
No se presenta como reconstrucción limpia de todas las dependencias.

Hay QUINCE ejemplos comprobados en los dos módulos: once usan decide
directamente, tres reescriben con el teorema de borrado y después usan decide,
y uno especializa la cota general (3088) sin evaluar independientemente el
coste del programa. No se presentan los quince como experimentos independientes.
Incluyen una arena con DOS capas perdedoras sucesivas, el resultado parcial
tras una sola ronda, regiones mixtas, B universal/vacío, subarena vacía,
arena vacía y parada temprana del test de vacío (costes 7 frente a 14).
No sustituyen la demostración universal ni son mediciones de tiempo real.

Se leyeron VEINTISÉIS consultas explícitas `#print axioms`:

- Funcional: `maskSet_maskDiff`, `emptyScan_spec`, `maskEmpty_spec`,
  `removalMask_correct`, `reducedMask_total`, `reducedMask_closed`,
  `eliminate_value_congr`, `eliminateMask_spec`, `solveMask_correct`,
  `solveMask_finishes`, `solveMask_regions`.
- Coste: `maskDiffTimed_value`, `maskDiffTimed_cost`, `emptyScanTimed_value`,
  `emptyScanTimed_bound`, `maskEmptyTimed_value`, `maskEmptyTimed_bound`,
  `removalMaskTimed_value`, `removalMaskTimed_bound`, `eliminateMaskTimed_value`,
  `eliminateMaskTimed_bound`, `solveMaskTimed_value`, `solveMaskTimed_bound`,
  `vertices_le_edges`, `solveMaskTimed_nm`, `solveMaskTimed_spec`.

Todas sus dependencias están incluidas en
`[propext, Classical.choice, Quot.sound]`; ocho consultas no requieren elección.
No aparece `sorryAx` ni axiomas matemáticos propios/heredados en estas
DEPENDENCIAS finales. No se han escrito sorry ni añadido axiomas, ni se
ha supuesto la corrección o la cota como hipótesis.
No hay errores NI advertencias en los dos módulos nuevos en el log final;
persisten las advertencias de los módulos anteriores.
No se ejecutaron `lake test`, `lake lint`, la acción separada `axiom-audit`
ni verificadores externos. Se revisaron las consultas explícitas indicadas.
No se generó documentación pública: docgen permanece reservado a main.

### Conservación y siguiente punto de continuidad

La integración indexada del solver, la igualdad exacta de regiones, la
suficiencia del presupuesto y el coste compuesto ABSTRACTO quedan cerrados.
No reabrirlos como pendientes ni confundirlos con un certificado de runtime.

Siguiente frente: construcción efectiva de la arena finita ACG × CGS, con
índices, propietarios, aristas y condición Büchi, y enlace con `Adjacency n`
y `solveMask`. Hay que demostrar correspondencia con la semántica del juego
ya verificada; no volver a demostrarla desde cero. Después, componer el
procedimiento ATL + CGS finito → YES/NO y el coste de construir la arena.
La extracción ejecutable de estrategias, Python y la coordinación de la tesis
siguen siendo cuestiones separadas, sin certificación implícita por este cierre.

Solo se añaden los dos módulos y sus objetivos, y se actualiza este registro
conservando los bloques anteriores. Todos los módulos previos, main,
el repositorio Python, MAIN_REVISADO.tex y el ZIP original permanecen intactos.
No se han ejecutado pruebas/experimentos Python ni se entrega una revisión LaTeX.
Código y registro quedan guardados en GitHub, rama `codex/lean-baseline`,
no solamente en un entorno temporal. El cierre documental se marca `[skip ci]`:
no altera código/configuración comprobados ni se le atribuye otra compilación
independiente posterior.

## Bloque verificado: soportes mínimos y transiciones ejecutables para la arena finita

Base: `7f18f1e532825bb6a5e4e7ccab680f62b5114635`, cierre del solver indexado.
Archivos nuevos en la RAÍZ: `ACGMinimalSupports.lean` y
`ACGExecutableTransition.lean`, ambos añadidos como bibliotecas y objetivos
explícitos de `lake build`. No se retiran objetivos ni se modifican los
módulos Lean anteriores. Se completa la PRIMERA PIEZA del constructor finito:
no la arena completa, su enlace a Adjacency ni el model checker compuesto.

### Referencia documental y motivo del bloque

Lectura dirigida de MAIN_REVISADO.tex, sección Acceptance Game Construction,
líneas de fuente 3437–3636: la familia de soportes debe contener TODOS los
modelos mínimos de la transición instanciada, no un único modelo escogido.
Los vértices auxiliares conservan la configuración de origen y la elección
de soporte. La existencia de un soporte mínimo dentro de una valoración
satisfactoria es el paso local necesario antes de construir ese grafo.
No se rehace la auditoría completa ni se modifica el alcance matemático.

Se leyó el miembro MAIN_REVISADO.tex del ZIP montado como
`TESIS_REVISION_v01.zip`, sin modificar el archivo ni extraer sobre el original.
Identificadores de la copia consultada, no nombres nuevos de versión:

- ZIP: 6655154 bytes; SHA-256
  `b5438b08f4cfb1a0eae6743a921cf374b4f57ac39cbb3cf4aaaba5ef3b4907dc`.
- Miembro MAIN_REVISADO.tex: SHA-256
  `e70a4127f18b79167072c63f80928311b53be1a2232b384cccead91e30bfaa9b`.

Se mantiene la identificación recuperada del cuerpo v0.27–v0.29 con cabecera
antigua desactualizada. No se afirma que nunca hubiera una entrega posterior.
Las búsquedas de Files sobre la conversación no devolvieron estos materiales;
la lectura dirigida se hizo sobre el ZIP realmente montado. No se atribuye
una nueva lectura íntegra de las conversaciones anteriores a este bloque.

### Enumeración ejecutable y contrato exacto

En `ACGMinimalSupports`, `candidateList` sigue la sintaxis de PosBool:
conjunción forma todas las uniones de candidatos y disyunción conserva ambas
familias. `toFinset` elimina duplicados y `prune` retira candidatos que tienen
un candidato propio menor. Solo se exige igualdad decidible de los códigos
de átomos para ejecutar. No se enumeran todos los predicados del universo
ni se exige finitud del tipo de átomos.

`candidateList_spec` demuestra satisfacción y pertenencia a los átomos que
aparecen en la fórmula. `candidateList_complete` encuentra un candidato
dentro de CUALQUIER valoración satisfactoria, incluso un predicado infinito.
`prune_covers` demuestra por descenso de cardinalidad que la poda conserva
un testigo contenido en cada candidato original.

`mem_minimalSupports_iff` caracteriza EXACTAMENTE la salida mediante
`IsMinimalSupport`: satisfacción y ausencia de un subconjunto propio
satisfactorio entre TODOS los conjuntos finitos, no solo entre candidatos.
`minimalSupports_exact` incorpora además contención en los átomos de la fórmula.
`eval_iff_minimalSupport` demuestra:

    evalPosBool Y f ↔ ∃ H ∈ minimalSupports f, ∀ x ∈ H, Y x

La salida es una anticadena. Se diferencian correctamente familia vacía
(ningún modelo) y familia que contiene el soporte vacío (éxito sin obligaciones).
Si aparece el soporte vacío, es el único soporte mínimo. Estos resultados
justifican la futura conexión a los sumideros, pero aún no construyen sus aristas.

`candidateList_length`, `minimalSupports_card_le` y
`minimalSupports_support_card_le` dan cotas de cardinalidad calculadas por
la sintaxis. No son cotas de tiempo de las operaciones Finset ni garantías
polinomiales para transiciones booleanas positivas arbitrarias.

### Enlace con el compilador existente y coaliciones fieles

`ACGExecutableTransition.Atom` representa silent, box y diamond con destino
ya resuelto y código de coalición. `evaluate` instancia los tests mediante
la letra booleana y conserva la estructura estratégica. Resuelve los destinos
ANTES de calcular soportes: referencias distintas al mismo estado no se
confunden con obligaciones distintas. No complementa otra vez las coaliciones
que ya ha complementado `emit` al tratar una polaridad negativa.

`evaluate_correct` demuestra igualdad con el `evalWith` EXISTENTE después
de decodificar los átomos. `supports_coverage` relaciona satisfacción semántica
con los soportes enumerados sin exigir inyectividad de códigos. Ese resultado
es LOCAL: no se presenta como transporte de estrategias de juegos infinitos.

Para caracterizar exactamente los soportes mínimos semánticos por imágenes,
`supports_decoded_exact` utiliza la inyectividad de la decodificación de
coaliciones. `decodeCoal_injective` la DEMUESTRA para los códigos nativos
Agt → Bool. `boolean_supports_decoded_exact` usa esa prueba y no exige al
usuario un nuevo axioma o una hipótesis injustificada de representación fiel.
La igualdad sobre átomos con coaliciones Prop aparece únicamente en el teorema
de interpretación; no es un oráculo usado por el programa ejecutable.

`programSupports` toma directamente `Program`, `ProgramState`, `programSchema`
y `resolveRef` del compilador ya verificado. `programSupports_coverage` está
enunciado sobre la transición delta de `programACG`, no sobre un automáta nuevo
sin conexión con la implementación anterior.

`emit_shape_bounds`, `emit_supports_bounds` y `programSupports_bounds` prueban
para las transiciones que emite este compilador, incluyendo ambas polaridades:

    número de soportes mínimos ≤ 2
    cardinalidad de cada soporte mínimo ≤ 2

Es un resultado de TAMAÑO LOCAL específico de emit. No se extiende a todo
PosBool ni acota por sí solo el tiempo del constructor, las consultas al
almacén del programa, la comparación de coaliciones, los movimientos CGS o
el número total de vértices y aristas del juego.

### Versiones y comprobaciones realmente ejecutadas

Enumerador introducido en `0d1da12aba43b0739f4f01e7f4fe37e16f0b6198`;
interfaz con el compilador en `9d672cbc24d06bed4705799671e253087fc2a4c6`.
La primera CI `35091956838`, trabajo `104780118969`, falló; se leyó su log.
Dos errores auxiliares: una inclusión escrita como cuantificación necesitaba
anotación explícita para usar trans, y un lema de cardinalidad necesitaba
el argumento lista. La CI `35092154244` también consta fallida; no se leyó
ese segundo log por separado. Ninguna se considera verificación global.

`0260ef88d6249e8cb7e4960cfeb2afcfed3fc1e3` corrige esos dos pasos, actualiza
la táctica de empuje de negación y omite dos instancias decidibles que eran
innecesarias en lemas auxiliares. No cambia el enumerador, la evaluación,
los contratos de corrección ni las cotas de tamaño; no debilita los resultados.

Commit de CÓDIGO Y CONFIGURACIÓN finalmente comprobado:
`0260ef88d6249e8cb7e4960cfeb2afcfed3fc1e3`.
[GitHub Actions 35092555539](https://github.com/david-arruga/ATL-LEAN/actions/runs/35092555539),
trabajo `104782071897`: `completed`, `success`, 16 de septiembre de 2026.
Se leyó el log completo con Lean 4.33.1 y Mathlib v4.33.1:
`Built ACGMinimalSupports (4.3s)`,
`Built ACGExecutableTransition (2.2s)` y
`Build completed successfully (782 jobs)`.
Los dos módulos nuevos se construyeron; los anteriores reutilizaron caché.
No es una reconstrucción limpia de toda la biblioteca ni del backend.

Se comprobaron DIECINUEVE ejemplos, todos `example ... := by decide`:
ocho del enumerador y once de transiciones. Incluyen alternativas distintas,
conjunciones, repeticiones, absorción, modelos vacíos e imposibles, literales
negados, referencias que se resuelven al mismo destino, G negativo, U en ambas
polaridades y dos pruebas sobre el programa literal realmente producido por
`compileInput`. Son regresiones concretas adicionales a los teoremas generales,
no experimentos Python, mediciones temporales ni pruebas de toda la arena.

Se leyeron VEINTISÉIS consultas explícitas `#print axioms`:

- Soportes: `candidateList_spec`, `candidateList_complete`, `prune_covers`,
  `mem_minimalSupports_iff`, `minimalSupports_exact`, `eval_iff_minimalSupport`,
  `minimalSupports_antichain`, `empty_mem_iff`, `minimalSupports_nonempty_iff`,
  `eq_singleton_empty_of_empty_mem`, `candidateList_length`,
  `minimalSupports_card_le`, `minimalSupports_support_card_le`, `minimalSupport_image`.
- Transiciones: `Atom.decode_injective`, `literalValue_correct`, `evaluate_correct`,
  `supports_exact`, `supports_coverage`, `supports_decoded_exact`,
  `decodeCoal_injective`, `boolean_supports_decoded_exact`, `emit_shape_bounds`,
  `emit_supports_bounds`, `programSupports_coverage`, `programSupports_bounds`.

Todas sus dependencias están incluidas en
`[propext, Classical.choice, Quot.sound]`; cuatro consultas no requieren elección.
No aparece `sorryAx` ni ningún axioma matemático propio/heredado del proyecto
en esas DEPENDENCIAS finales. No se ha escrito sorry ni introducido axiomas,
ni se ha supuesto la corrección del enumerador o de la evaluación como hipótesis.
Los dos módulos nuevos terminan SIN errores NI advertencias; permanecen las
advertencias históricas de otros módulos. No se ejecutaron `lake test`,
`lake lint`, la acción separada `axiom-audit` ni verificadores externos.
La comprobación descrita son el build y las consultas explícitas anteriores.
Docgen continúa omitido en esta rama; no se ha publicado documentación privada.

### Conservación y siguiente punto de continuidad

Quedan cerrados el enumerador exacto de soportes mínimos, su interpretación
local y el enlace de evaluación/soportes con las transiciones reales del
compilador, junto a las cotas locales de tamaño. No se reabren como pendientes.
No se ha construido todavía un objeto Adjacency desde ACG × CGS ni se llama
al solver desde este constructor; no hay nuevo teorema completo de YES/NO.

Siguiente pieza concreta: representación y enumeración efectivas de los
movimientos estratégicos del CGS finito, con pruebas de correspondencia;
después, vértices etiquetados por configuración/soporte/átomo/movimiento,
propietarios, aristas, sumideros y condición Büchi. Debe preservarse el orden
box (existe movimiento de coalición, todas las respuestas) y diamond
(todos los movimientos complementarios, existe respuesta), sin alterar
silenciosamente coaliciones ni avanzar el CGS en un paso silent.

La indexación del grafo, la totalidad de su entrada al solver y el transporte
global de estrategias/aceptación siguen siendo obligaciones distintas de la
equivalencia LOCAL probada aquí. Se reutilizará la equivalencia semántica
previa y el solver cerrado, no se repetirán sus demostraciones desde cero.
Luego corresponderán la composición ATL + CGS finito → YES/NO y el coste
de construir la arena. No hay certificación implícita de Python o del runtime.

Solo se añaden los dos módulos y sus objetivos de compilación, y se actualiza
este registro manteniendo los bloques anteriores. Los módulos Lean previos,
main, el repositorio Python, MAIN_REVISADO.tex y el ZIP original permanecen
intactos. No se ejecutan pruebas/experimentos Python ni se entrega una nueva
revisión LaTeX. Código y registro quedan guardados en GitHub, rama
`codex/lean-baseline`, no solamente en un entorno temporal. El cierre documental
se marca `[skip ci]`: no altera el código/configuración verificados ni se le
atribuye otra compilación independiente posterior.
