# Continuidad — generación de filas estructurales e indexación (18/09/2026)

## Rectificación del registro

Al retomar el bloque siguiente se detectó una transcripción errónea: la versión
inicial de este checkpoint y su resumen indicaban 870 trabajos. El registro real
del trabajo `105566346760`, ejecución `35334577360`, termina con
`Build completed successfully (1066 jobs)`. Se corrigen las dos menciones de
este documento. El commit comprobado, el resultado satisfactorio y el alcance
de sus garantías no cambian. El dato 870 queda sustituido, no corresponde a
una segunda ejecución ni a otra versión del código.

## Estado y versiones

Repositorio privado: `david-arruga/ATL-LEAN`.
Rama de desarrollo: `codex/lean-baseline`.
Base de este bloque: `4bac6d46c7530af8da51af09ffe0ce6dc657b98a`.
Código y configuración comprobados: `f75b3c4adab83aa77cbea8195aed95f6ea3e24dc`.
GitHub Actions: ejecución `35334577360`, trabajo `105566346760`, intento 1,
workflow `Lean Action CI`, resultado consultado `completed / success`.
El registro de compilación informa `Build completed successfully (1066 jobs)`.

Este bloque amplía la frontera del coste: antes se recibían filas estructurales
ya construidas; ahora se reciben datos locales preparados y se construyen,
deduplican e indexan las filas. NO cierra aún el coste completo de construir
la arena ni el coste total del model checker.

El cierre anterior de indexación sigue vigente en
`docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md` (código `5c704902`,
CI `35331180857`). Se supera parcialmente su pendiente de generar las filas:
la generación desde datos locales está cubierta, pero preparar esos datos y
el objeto completo de entrada al solver sigue pendiente.

## Cambios guardados

Tres módulos nuevos, todos en la raíz:

- `ACGFiniteListCost.lean`: recorridos, filtrado, concatenación, búsqueda de
  pertenencia y deduplicación instrumentados, con igualdad de valores y cotas.
- `ACGFiniteDirectRowCost.lean`: datos locales `RowJob`, generación instrumentada
  de filas para los nueve casos de vértices y enlace con `successorList`.
- `ACGFinitePreparedRowsCost.lean`: generación de todas las filas y composición
  efectiva con el indexador ya verificado, con certificado conjunto.

`lakefile.toml` añade los tres módulos como bibliotecas y objetivos explícitos,
conservando los objetivos anteriores. La comparación entre la base y el commit
comprobado contiene únicamente estos tres módulos y `lakefile.toml`.

No se modifican los compiladores, las definiciones anteriores de la arena,
las pruebas de aceptación, los módulos de indexación anteriores ni el solver.
Esta instrumentación es adicional; no sustituye silenciosamente una ruta
anterior ni cambia el alcance matemático de sus teoremas.

## Qué calcula la etapa nueva

La entrada de `runJobTimed` es un `RowJob`, no una fila de sucesores terminada.
Los casos son estado, soporte, átomo silencioso, átomo box, átomo diamond,
respuesta box, respuesta diamond y los sumideros top/bot.

Para estados, se recibe la lista local de soportes y se construyen sus vértices.
Para soportes, se recibe el universo de átomos y se recorre COMPLETO para filtrar
los que pertenecen al soporte. Para elecciones estratégicas, se recorren las
listas de movimientos y se construyen los vértices de elección.

En las respuestas estratégicas, se recibe la lista de movimientos y la elección
fijada: se aplica `combineCodes` y `tau` a cada movimiento, se deduplican los
estados de respuesta, se construyen sus vértices y se añade el sumidero.
La fila final pasa además por una deduplicación de vértices. Ambos niveles se
contabilizan; las respuestas repetidas no se omiten del volumen de entrada.

`dedupTimed` conserva la última aparición, igual que el valor de `List.dedup`.
La cota corresponde a esta implementación instrumentada recursiva; no prueba
igualdad de la traza ni del coste del backend de mathlib.

`rowsThenIndexTimed` ejecuta `runJobsTimed` y entrega sus filas realmente
calculadas a `ListIndex.indexRowsTimed`. Su contador suma ambos costes más
el cargo de composición. No se inventa una segunda salida ni se devuelve
por definición una fila supuestamente correcta sin calcularla.

## Garantías de valor

`runJobTimed_jobOf`: igualdad exacta de LISTAS con `successorList`, incluido
el orden, al usar los datos canónicos descritos por `jobOf`.
`runJobTimed_mem_iff`: pertenencia equivalente a los sucesores estructurales.
`runJobTimed_nodup`: las filas producidas no tienen duplicados.

`runJobs_rowJobs_value`: las filas generadas coinciden con `structuralRows`.
`rowsThenIndex_value`: las listas de índices coinciden exactamente con
`directSuccRow` proyectado mediante `Fin.val`, en el mismo orden de fuentes.
`rowsThenIndex_valid`: todo índice de destino producido está dentro de rango.
`prepared_rows_certificate`: reúne igualdad del resultado y cota del contador.

Las condiciones canónicas no se presuponen para cualquier dato arbitrario:
los puentes con la arena se aplican a los `RowJob` preparados mediante `jobOf`
y `rowJobs`. Las cotas genéricas de procesamiento sí cubren sus entradas
correspondientes sin postular la respuesta deseada.

La salida del módulo compuesto sigue siendo una lista de listas de naturales.
Todavía no se empaqueta como `Adjacency` ni se ejecuta el solver desde esa
función compuesta. La corrección previa de la ruta directa permanece vigente;
no se repiten aquí soundness/completeness ni las pruebas del solver.

## Modelo de coste y cotas

Los contadores son un modelo abstracto de operaciones explícitamente cobradas,
NO una certificación del tiempo físico, costes en bits, pila, asignación o GC.

`Prices` asigna cargos para una consulta de pertenencia al soporte, una llamada
a la función de resultado (`combineCodes` + `tau`), una igualdad de estados y
una igualdad de vértices. El indexador conserva su precio separado `k` para
una consulta de igualdad. No se demuestra que estos callbacks o igualdades
estructuradas tengan coste constante en una implementación de máquina.
Los constructores de etiquetas/tuplas tienen cargo unitario en este modelo
y comparten los datos suministrados. Los recorridos y constructores de listas
se contabilizan explícitamente.

Para d entradas ANTES de eliminar duplicados:

```text
D(k,d) = dedupBudget k d = 1 + 4*d + (k+3)*d*d
coste(dedupTimed k xs) <= D(k, length xs)
```

Es una cota polinómica deliberadamente holgada, no una afirmación de coste
cuadrático exacto para toda entrada. No se reemplaza d por el número de valores
distintos de salida.

El presupuesto de una fila j es:

```text
jobBudget(c,j) = rawBudget(c,j) + D(c.vertexEq, rawSize(j)) + 1
J(c,jobs) = jobsBudget(c,jobs)
          = 1 + sum_{j en jobs} (jobBudget(c,j) + 3)
```

`rawBudget` y `rawSize` retienen los tamaños de las listas locales de soportes,
átomos o movimientos. En particular, los casos de respuesta incluyen el coste
de aplicar el resultado a TODOS los movimientos y de deduplicar sus estados.

Para n = `ArenaSize C p E letter`, m = `edgeCount (adjacency C p E letter)`
y los trabajos canónicos correspondientes a `List.finRange n`:

```text
coste(rowsThenIndexTimed) <= J + [1 + 4*n + m*(4 + (k+3)*n)] + 1
```

El término entre corchetes es la cota anterior de indexación, ahora aplicada
a filas efectivamente generadas por la primera etapa. No se declara que J
sea una constante, ni que todo el constructor sea lineal o cueste O(n*m).
No se elimina el factor de representación de coaliciones `2^|Agt|` ni se
trasladan sin prueba constantes de una arena reducida a la arena expandida.

## Comprobaciones realmente ejecutadas

Se ejecutó `lake build` en GitHub Actions con Lean 4.33.1 y las dependencias
fijadas del repositorio. Se utilizó caché: los módulos anteriores pueden
aparecer como Replayed. Los tres módulos nuevos aparecen como Built en el
registro final, y el conjunto termina correctamente con 1066 trabajos.
No es una reconstrucción limpia de todas las dependencias ni un benchmark
del algoritmo sobre CGS.

Se leyeron las 37 salidas explícitas de `#print axioms` de los módulos nuevos:
18 en ListCost, 13 en DirectRowCost y 6 en PreparedRowsCost.
Todas sus dependencias están contenidas en `propext`, `Classical.choice` y
`Quot.sound`; una consulta no depende de axiomas. No aparece `sorryAx` en
esas consultas. No se añadieron sorry ni axiomas propios.

Se compilaron ocho ejemplos de cómputo: cuatro mediante `by decide` en el
módulo genérico y cuatro por `rfl` en filas y lotes. Cubren vacío, duplicados,
conservación de la última aparición, colisiones de resultados, sumideros y
lotes. Estos ejemplos no sustituyen los teoremas universales ni constituyen
experimentos Python.

Se leyeron registros de intentos fallidos, incluidos `35333166912` y
`35333877975`, y se corrigieron pruebas aritméticas, imports, igualdades de
valores intermedios, los puentes de enumeración y la inferencia de tipos en
ejemplos. Esos intentos no se cuentan como cierres exitosos. La evidencia
final es el commit y la ejecución identificados al principio; se conserva
el historial de integración.

No se ejecutaron `lake test`, `lake lint`, `mk_all-check`, verificadores externos
ni la acción independiente `axiom-audit`. La revisión de las consultas explícitas
anteriores sí se realizó. Persisten advertencias de estilo e instancias no usadas.
Docgen se omite en esta rama; no se ha publicado documentación privada.

## Pendientes y siguiente paso concreto

La lista de vértices y los datos locales de cada `RowJob` deben estar preparados
ANTES de entrar en la función cuyo contador está acotado. Permanecen fuera:

1. Preparación de `jobOf`/`rowJobs`: cálculo de `programSupportList`, generación
   de `atomCodeList`, obtención/enumeración de movimientos según el contrato
   de entrada, selección de fuentes y construcción de la lista de trabajos.
2. Enumeración y deduplicación de `vertexList`, vectores de propietarios y
   Büchi, y empaquetado de los índices calculados como entrada del solver.
3. Composición de toda esa preparación con indexación, consulta inicial y
   solver; estas dos últimas fases tienen resultados anteriores separados.
4. Refinar o justificar los precios de las consultas si se pretende una cota
   para implementaciones concretas, y no únicamente el modelo abstracto.

Siguiente bloque: instrumentar la preparación que alimenta `RowJob`, empezando
por los soportes de transición (`programSupportList`) y el universo de átomos
(`atomCodeList`), con sus puentes de valor. Después cerrar enumeración de
vértices/orden de fuentes y empaquetado. No repetir la corrección lógica.
Una llamada a `jobOf` desde un wrapper no puede introducirse sin contabilizar
su trabajo y presentarse después como preparación gratuita.

## Persistencia y relación con los otros frentes

Los módulos y la configuración están guardados en GitHub en el commit comprobado.
Este checkpoint y su enlace en README son cambios documentales posteriores
con `[skip ci]`, no otra compilación Lean independiente. Una copia descargable
del resumen, cuando se entregue, es una ayuda de continuidad, no la tesis.

`main` conserva `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.
No se fusionó ni se borró historia. No se modificó el repositorio Python,
no se ejecutaron nuevos experimentos Python y no se certificó ese programa.
MAIN_REVISADO.tex y el ZIP de la tesis no se modificaron; no se compiló LaTeX.
El estado documental de la tesis y sus versiones no se sustituyen por esta nota.

Fuentes técnicas: archivos del commit `f75b3c4adab83aa77cbea8195aed95f6ea3e24dc`,
comparación con `4bac6d46c7530af8da51af09ffe0ce6dc657b98a`, registro y estado de
https://github.com/david-arruga/ATL-LEAN/actions/runs/35334577360 .
