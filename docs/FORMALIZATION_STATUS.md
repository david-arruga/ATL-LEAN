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
- **Todavía pendiente:** representación e instrumentación de inicialización,
  operaciones de cola/tablas y salida del atractor; integración de la nueva
  función en la eliminación y transferencia de corrección/coste del solver;
  construcción efectiva de la arena finita ACG y enlace con el tipo del
  solver; composición ejecutable completa desde ATL y CGS finito hasta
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

## Nuevo bloque: preparación por adyacencias y coste abstracto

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

### Límites, conservación y siguiente paso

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
