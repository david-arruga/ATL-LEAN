# Continuidad — preparación local de soportes y átomos (18/09/2026)

## Resultado y versiones

Repositorio privado: `david-arruga/ATL-LEAN`.
Rama: `codex/lean-baseline`.
Base del bloque: `04f8289b0eca4afbe45785d9eb7684f8307a5429`.
Código y configuración comprobados: `aa384b7224623b53d9abd72911c82bfac04398e6`.
Lean fijado: `leanprover/lean4:v4.33.1`.
CI: ejecución `35338848658`, trabajo `105579890391`, intento 1,
`Lean Action CI`, resultado consultado `completed / success`.

El bloque cierra la preparación instrumentada de `programSupportList` y
`atomCodeList`, y su composición efectiva con las filas de estado y de soporte.
NO cierra todavía la preparación de todos los `RowJob`, la enumeración completa
de vértices, el empaquetado de la arena ni el coste total del model checker.
Los datos de partida son un `Program` ya compilado, la interfaz `Listing` y
los argumentos/funcciones locales indicados en cada definición.

## Cambios guardados

Cinco módulos nuevos, todos en la raíz, inscritos como objetivos y bibliotecas
en `lakefile.toml`:

- `ACGFinitePreparationPrimitives.lean`: flatMap, filtro con predicado instrumentado,
  recorrido universal y construcción de rangos finitos con acumulador.
- `ACGFiniteSupportPreparationCost.lean`: candidatos y poda ordenada, con
  igualdad exacta con `minimalSupportList` y cotas de sus contadores.
- `ACGFiniteProgramSupportCost.lean`: búsqueda del nodo almacenado, emisión,
  evaluación de la transición y preparación completa de sus soportes.
- `ACGFiniteAtomPreparationCost.lean`: construcción de estados de programa y
  del universo completo de átomos desde la lista de coaliciones suministrada.
- `ACGFiniteLocalRowPreparationCost.lean`: los soportes/átomos calculados se
  entregan al constructor de filas previo; ambas etapas suman su contador.

La comparación base -> commit comprobado contiene estos cinco módulos,
`lakefile.toml`, una ampliación de diagnóstico del workflow y la rectificación
documental del número de trabajos del bloque anterior. No cambia las
implementaciones anteriores del compilador, arena, indexador o solver.
No se sustituyen las pruebas semánticas ni se repite su auditoría completa.

## Frontera de valor: qué se construye realmente

`candidateTimed` construye las listas de candidatos de la fórmula booleana.
En una conjunción calcula los candidatos de ambos hijos una vez y comparte
la lista del segundo hijo durante el producto. `pruneOrderedTimed` recorre
la lista de candidatos y comprueba la condición de minimalidad mediante
recorridos universales sobre esa misma lista. No recibe soportes mínimos
ya calculados ni usa una consulta-oráculo de minimalidad.

`minimalSupportTimed_value` prueba igualdad de LISTAS con `minimalSupportList`.
Se conserva su orden y multiplicidad: por ejemplo, dos candidatos iguales
de una disyunción pueden permanecer repetidos. No se confunde esta lista
con su conversión a Finset ni con una lista deduplicada.
`minimalSupportTimed_mem_iff` enlaza además con `IsMinimalSupport` existente.

`lookupTimed` busca por cuenta descendente usando el tamaño almacenado,
sin recalcular `List.length` en cada paso. `lookupTimed_value`, junto con
`Store.size_ok`, justifica la igualdad con el nodo de la búsqueda anterior.
Es una implementación adicional con el mismo valor, no una prueba del coste
de la implementación antigua que recalcula longitudes.

`programSupportTimed` ejecuta búsqueda/emisión, evalúa la transición usando
la letra y `resolveRef`, construye candidatos y los poda. La salida de cada
etapa alimenta efectivamente a la siguiente. `programSupportTimed_value`
prueba igualdad exacta con `programSupportList`.

`programStatesTimed` construye los índices y ambas polaridades; su valor es
`programStateList`. `atomCodeTimed` utiliza esos estados calculados para
construir un átomo silencioso y dos estratégicos por coalición y estado.
`atomCodeTimed_value` prueba igualdad exacta con `atomCodeList`, incluido
el orden del universo completo. No se sustituye por la arena de átomos usados.

`stateRowTimed` y `supportRowTimed` entregan las listas recién calculadas a
`runJobTimed`. Sus teoremas `_value` prueban igualdad exacta con las respectivas
filas de `successorList`. Sus teoremas `_bound` suman la preparación, el
presupuesto de la fila anterior y un cargo de composición. Los otros casos
de fila conservan su resultado anterior, cuya frontera eran datos preparados;
este módulo NO afirma haber instrumentado toda su preparación.

## Modelo de coste y cotas verificadas

Los contadores modelan operaciones de código fuente con cargos explícitos.
No son certificados de tiempo físico, costes en bits, pila, asignación, GC
ni de la traza del backend Lean/mathlib. Se comparten cargas útiles; no se
cobra una copia bit a bit de cada estado, máscara o referencia.

`Prices` de preparación da precios abstractos para unión, inclusión de
Finsets, consulta de letra, resolución de referencia y complemento de
coalición. No demuestra cotas de máquina para esas operaciones. Los precios
de igualdad/pertenencia de las filas siguen siendo los del bloque anterior.

Los recorridos, concatenaciones y construcciones de listas están cobrados.
La emisión local tiene un cargo fijo de construcción más el precio de
complemento; no se recorre una fórmula arbitrariamente grande bajo ese cargo.
Se usa el esquema local emitido por un nodo del programa, cuyo tamaño está
acotado por cinco en los resultados existentes.

Escribiendo r = `p.store.next` (pares almacenados, no número de estados de
la arena) y c = `E.coalitions.length`:

```text
coste(programStatesTimed p) <= 3 + 16*r
coste(atomCodeTimed C p E) <= 5 + 36*r + 38*r*c
```

La segunda cota incluye construir los estados de programa y todos los bloques
de átomos. NO incluye generar la lista de coaliciones de `Listing`.
El resultado anterior `listing_coalitions_length` sigue identificando c con
`2^|Agt|` para esta representación completa; no desaparece ese factor.

Para una transición de programa:

```text
coste(programSupportTimed prices p q letter)
  <= 104 + 4*r + prices.flip
           + 5*prices.letter + 5*prices.resolve
           + 2*prices.union + 8*prices.subset
```

La cota conserva el coste lineal de buscar el nodo en el almacén de listas.
Las cotas locales se demuestran por la forma del nodo emitido: presupuesto
de candidatos <= `37 + 2*kUnion`, y candidatos más poda <=
`69 + 2*kUnion + 8*kSubset`. No se añade como hipótesis que cualquier fórmula
booleana arbitraria tenga pocos soportes. El módulo genérico mantiene su
presupuesto recursivo y una poda cuadrática en el número de candidatos.

Para las dos composiciones con filas:

```text
coste(stateRowTimed)
  <= programSupportBudget + jobBudget(fila de estado canónica) + 1
coste(supportRowTimed)
  <= atomBudget + jobBudget(fila de soporte canónica) + 1
```

Estos resultados no suman todavía indexación, empaquetado ni solver dentro
de un único procedimiento completo. Las cotas anteriores de esos componentes
permanecen disponibles con sus respectivas fronteras de entrada.

## Comprobaciones y evidencia conservada

La ejecución final del workflow registra éxito tanto en `lean-action` como
en `Capture development diagnostics`. Este último paso ejecuta otro
`lake build` incremental sobre el mismo commit y conserva:

- `commit.txt`: `aa384b7224623b53d9abd72911c82bfac04398e6`.
- `exit-code.txt`: `0`.
- `lake-build.log`: final `Build completed successfully (1076 jobs).`
- `errors.txt` y `proof-summary.txt`: extractos del mismo registro.

Artefacto privado: `lean-development-diagnostics`, ID `10543704062`,
ejecución `35338848658`; retención configurada de siete días. Se descargó
y examinó el ZIP. El log conservado procede del SEGUNDO build incremental,
en el que los cinco módulos nuevos aparecen como `Replayed`; no se presenta
como reconstrucción limpia ni como log completo del runner del primer paso.
La repetición diagnóstica no sustituye ni oculta el resultado del build principal.

Se verificaron las 41 salidas de `#print axioms`, leyendo también las listas
de dependencias partidas en varias líneas: 10 + 7 + 13 + 7 + 4 por los módulos
anteriores. Todas están contenidas en `propext`, `Classical.choice` y `Quot.sound`;
una consulta no depende de axiomas. Ninguna contiene `sorryAx` o axiomas propios.
El análisis del log devuelve cero líneas de error y las 41 consultas esperadas.
No se introdujeron `sorry`, axiomas propios ni hipótesis que sustituyan pruebas.

Los módulos incluyen diez ejemplos `by decide`: tres de primitivas, cuatro
de soportes y tres del programa literal/estados de programa. Compilan junto
con los teoremas generales; no son experimentos Python ni sustituyen pruebas
universales. No se ejecutaron benchmarks, verificadores de kernel externos,
`lake test`, `lake lint` ni la acción independiente `axiom-audit`.
La extracción local de datos mediante Python es procesamiento de logs,
no ejecución ni certificación de la implementación Python de ATL->ACG.

Hubo intentos fallidos antes del cierre. Los artefactos de `e3e13b1f` y
`91fbb8d1` localizan, respectivamente, un objetivo abierto en la equivalencia
de la poda y la segunda polaridad de `next` en la cota local. Se corrigieron
las pruebas, no los enunciados ni los algoritmos. Las salidas provisionales
con `sorryAx` de esos builds fallidos no cuentan como evidencia de verificación.
La afirmación intermedia de que los dos primeros módulos ya compilaban fue
prematura y quedó rectificada; el cierre fiable es el identificado arriba.
Persisten advertencias de estilo/instancias sin usar.

## Rectificación del cierre anterior

El bloque anterior, código `f75b3c4a`, CI `35334577360`, informó realmente
1066 trabajos, no 870. Se corrigió `CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md`
con una nota expresa y el README actualizado recoge 1066. No cambia su
resultado de éxito ni sus 37 consultas de axiomas. El resumen descargado en
el turno anterior puede conservar la cifra errónea: esta nota la sustituye.
1076 corresponde al bloque nuevo; 1066 al anterior.

## Pendientes y siguiente paso

Siguen suministrados el programa compilado, `Listing` (en particular sus
coaliciones/movimientos), la letra y los datos del vértice fuente. No se ha
instrumentado la generación de todas las máscaras ni la obtención/enumeración
de movimientos a partir de una representación concreta del CGS.

Siguiente bloque: completar la preparación global de vértices y fuentes de
filas, reutilizando los generadores comprobados, y conectar los restantes
casos de `RowJob` bajo un contrato explícito de movimientos. Se debe cobrar
la enumeración/deduplicación de `vertexList`, construir el orden de fuentes y
los trabajos, y decidir en el código si el universo de átomos se comparte una
vez o se regenera. `supportRowTimed` cobra su generación en CADA llamada;
no puede descontarse ese trabajo de un lote sin implementar el uso compartido.

Después quedan propietarios, máscara Büchi, empaquetado de los índices como
`Adjacency` y composición con indexación, búsqueda inicial y solver.
No repetir la corrección lógica ni declarar el constructor completo cerrado
por llamar a funciones no contabilizadas desde un wrapper.

## Persistencia y otros frentes

Los cinco módulos, configuración, diagnóstico de CI y rectificación anterior
están en GitHub en el commit comprobado. Este checkpoint y el README son
commits documentales posteriores con `[skip ci]`, no otra compilación.
El ZIP del diagnóstico existe como artefacto privado con caducidad y como
copia descargada en esta conversación; no es un paquete autónomo del repositorio.
Los scripts locales de extracción de logs no forman parte del código Lean.

`main` no se ha actualizado ni se ha borrado historia. No se ha modificado
el repositorio Python, MAIN_REVISADO.tex o el ZIP de la tesis; no se ha
compilado LaTeX. Esta nota no sustituye una futura entrega del MAIN actualizado.

Evidencia primaria: fuentes del commit comprobado y ejecución privada
https://github.com/david-arruga/ATL-LEAN/actions/runs/35338848658 .
