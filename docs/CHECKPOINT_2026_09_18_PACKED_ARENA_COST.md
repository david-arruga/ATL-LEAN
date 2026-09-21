# Continuidad — entrada completa del solver y coste de empaquetado (18/09/2026)

## Versiones y resultado

Repositorio privado: `david-arruga/ATL-LEAN`; rama: `codex/lean-baseline`.
Base del bloque: `9f1d6ffc2f5818b0b1c2b6bcd5ebc2f179ba47b8`.
Código y configuración comprobados: `00cabef7631f8f6fd5e409184c1a43e61d4aad58`.
Lean fijado: `leanprover/lean4:v4.33.1`, dependencias del repositorio.
GitHub Actions: ejecución `35347362613`, trabajo `105606945543`, intento 1.
Resultado consultado: `completed / success`, finalizado el 18/09/2026 a las
13:01:15 UTC. Pasaron el build principal y el diagnóstico incremental.

La preparación de propietarios, máscara Büchi y empaquetado queda cerrada.
`prepareArenaTimed` construye la ENTRADA COMPLETA del solver desde un Program
ya compilado, Listing y letra booleana. Devuelve una dimensión calculada, una
Adjacency de esa dimensión y su vector Büchi, junto con el contador acotado.
NO es todavía la función conjunta que compila la fórmula, localiza el índice
inicial, ejecuta el solver y devuelve la decisión con el coste de todas las fases.

## Cambios guardados

Cuatro módulos nuevos, en la raíz e incluidos en `lakefile.toml` como bibliotecas
y objetivos explícitos. La comparación base -> código comprobado contiene solo
estos cuatro módulos y lakefile; no cambia el workflow ni módulos anteriores.

| Módulo | Contenido | Consultas explícitas de axiomas |
|---|---|---:|
| ACGFiniteVectorPackingCost.lean | Construcción de arrays/vectores, medida de longitud y conversión Nat -> Fin con cotas. | 15 |
| ACGFiniteMetadataPacking.lean | Propietarios, aceptación Büchi con búsqueda de nodo y los tres vectores. | 10 |
| ACGFinitePackedArena.lean | Dimensión calculada, Adjacency, igualdad con la entrada directa y cota conjunta. | 12 |
| ACGFinitePackedArenaRegression.lean | Datos concretos, dos decisiones del solver y especialización de la cota. | 3 |

El cierre anterior de preparación global sigue vigente en
`CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md`; su pendiente de construir
propietarios/Büchi y empaquetar las filas queda superado por este bloque.
No se repiten las pruebas de aceptación ni la corrección lógica del solver.

## Qué calcula realmente el constructor

`prepareArenaTimed` ejecuta `prepareIndexedRowsTimed` una vez. Sus listas
calculadas de vértices y filas se entregan a `packKnownTimed`.
`lengthTimed` recorre esa lista de vértices y calcula la dimensión runtime:
no se vuelve a evaluar la enumeración de referencia de ArenaSize para obtenerla.

Los propietarios se calculan recorriendo los vértices. `buchiBitTimed` utiliza
`programNodeTimed` para los vértices de estado, incluyendo su búsqueda en el
almacén del programa; no se trata esa búsqueda como una consulta gratuita.
El sumidero top es aceptante y los demás casos no estatales se tratan según
`buchiBit`. Los teoremas de valor prueban igualdad con las funciones anteriores.

`finRowsTimed` recorre los índices naturales calculados y construye sus valores
Fin. Los límites provienen de las pruebas de la construcción, no de una hipótesis
sobre datos arbitrarios. No se descartan destinos inválidos ni se sustituyen por
cero o módulo. `arrayAccTimed` construye arrays mediante pushes, visitando las
listas; no se llama a una conversión List.toArray sin contabilizar su recorrido.

`packSizedTimed` reúne los vectores y sus obligaciones de ausencia de duplicados
y totalidad. Estas obligaciones se prueban a partir de las filas canónicas y
su correspondencia; las pruebas no reconstruyen datos durante la ejecución.
Las vistas toList y las listas canónicas usadas en los teoremas son especificación.

El resultado dependiente `Sigma SolverInput` transporta su dimensión calculada.
`prepareArenaTimed_value` prueba igualdad de TODO el resultado con:

```text
<ArenaSize C p E letter,
  <directAdjacency C p E letter, buchiVector C p E letter>>
```

Incluye dimensiones, propietarios, listas de sucesores en el mismo orden y
máscara de aceptación. No se limita a igualdad de conjuntos de aristas.
`packed_arena_certificate` reúne esa igualdad y la cota del contador de la
MISMA llamada. `packKnownTimed` y `packSizedTimed` también tienen sus contratos
de valor y coste, reutilizables para la próxima composición.

## Modelo de coste y cotas

Se mantiene el modelo abstracto de operaciones y los precios de las consultas
de los bloques anteriores. Un push de array recibe un precio unitario asignado;
no se demuestra aquí su tiempo de máquina, comportamiento del asignador ni una
cota amortizada del backend. Los constructores comparten cargas útiles y los
campos de prueba se borran. No se certifican costes en bits, tiempo físico,
memoria/pila, recolección de basura ni equivalencia de trazas del compilador.

Para r = p.store.next, n = ArenaSize y m = edgeCount de la adyacencia canónica:

```text
packVectorsTimed <= 13 + (29 + 4*r)*n + 3*m
packKnownTimed   <= 16 + (32 + 4*r)*n + 3*m
prepareArenaTimed <= globalRowsBudget + 17 + (32 + 4*r)*n + 3*m
```

La primera cota cuenta metadatos, conversión de todos los destinos y los tres
vectores. La segunda añade la medida de la dimensión y los registros. La tercera
incluye la preparación global previa y la composición efectiva. El factor 4*r
conserva el acceso al almacén del programa al calcular Büchi. `canonicalRows_mass`
identifica las entradas convertidas con el contador de aristas ya utilizado.

Las primitivas de conversión conservan las identidades EXACTAS:
`finRowTimed_cost = 1 + 3*length` y
`finRowsTimed_cost = 1 + 4*rows.length + 3*rowMass`.
La cota global sigue siendo conservadora: `globalRowsBudget` contiene los
presupuestos previos y sus dependencias de coaliciones/volúmenes/duplicados.
No se afirma una cota optimizada O(qT) ni se elimina el factor 2^|Agt|.
Queda por presentar/simplificar la cota compuesta en tamaños de entrada.

## Comprobaciones efectivamente ejecutadas

Artefacto privado `lean-development-diagnostics`, ID `10547353767`, ejecución
`35347362613`, caducidad informada 25/09/2026. Se descargó y examinó el ZIP:

```text
commit.txt: 00cabef7631f8f6fd5e409184c1a43e61d4aad58
exit-code.txt: 0
lake-build.log: Build completed successfully (1094 jobs).
SHA-256 ZIP: 01d8da6763218e43902c6141a6e5e20f4f13c9d1547640348d5221743b6d9137
```

El log conservado es el SEGUNDO build incremental; los cuatro módulos aparecen
como Replayed. Se comprobó por separado el éxito del paso principal. No es una
reconstrucción limpia ni una medición del tiempo del algoritmo sobre CGS.

Se verificaron las 40 consultas de axiomas, incluidas las dependencias multilínea:
15 + 10 + 12 + 3. Todas están contenidas en `propext`, `Classical.choice` y
`Quot.sound`; no aparece `sorryAx` ni un axioma propio/nativo en ninguna.
El procesamiento local del diagnóstico comprobó commit, código de salida,
conteos esperados, ausencia de errores y coincidencia del hash del ZIP.
Ese script procesa evidencia: no es otro verificador de Lean ni el Python de tesis.

Se compilaron diez comprobaciones concretas: tres de primitivas, cinco de
estructura del paquete y dos decisiones del solver. El ejemplo reutiliza el
CGS con un estado/agente/acción del bloque anterior: dimensión 23, vectores de
longitud 23 y 40 entradas de arista. Las decisiones comprueban la posición 0:
`packed_true_decision` obtiene `some true` y `packed_false_decision`, `some false`.
La letra false es una entrada estructural alternativa, no una codificación del
etiquetado matemático True del modelo. No se afirma satisfacción ATL de ese
modelo a partir de la prueba con letra false.

Estas dos decisiones se verifican con `decide +kernel`, sin native_decide.
Los mismos enunciados ya habían pasado como ejemplos con decide ordinario en
`5cb166171afe2f97fc6e2ca1e6612e6aa9285b80`, CI `35346585591`, trabajo
`105604477295`, diagnóstico con 1094 trabajos y 38 consultas. La revisión final
les da nombres y añade consultas explícitas de axiomas; no cambia el constructor,
los resultados esperados ni la cota. No se usa el tiempo de CI como benchmark.

Los fallos previos de integración se leyeron y corrigieron: dimensiones de
vectores, cierre de aritmética, sintaxis de registros e igualdad dependiente.
Durante una sustitución completa de archivo se cambió transitoriamente la
identidad finRowTimed_cost por una desigualdad en `540380e6`; se restauró
inmediatamente su igualdad original en `cc0d0da7`, antes de este cierre. No se
presenta esa versión transitoria como solución ni se debilita el resultado final.
Las salidas con sorryAx de builds fallidos no cuentan como evidencia de cierre.
No se introdujo sorry o un axioma propio para cubrir obligaciones pendientes.

No se ejecutaron lake test, lake lint, mk_all-check, una auditoría independiente
axiom-audit, verificadores externos ni compilación Lean local. Los builds fueron
en GitHub Actions. Persisten advertencias de estilo e instancias sin usar.
Docgen quedó omitido en la rama de desarrollo.

## Siguiente bloque y límites persistentes

El constructor completo de la ENTRADA del solver queda cerrado bajo el contrato
Program + Listing + letra y el contador abstracto especificado. Generar/leer
Listing desde datos brutos, implementar sus consultas con costes de máquina y
justificar precios físicos siguen fuera de ese contrato.

Siguiente paso: conectar búsqueda inicial y solver en una MISMA ejecución que
reutilice los datos generados. `prepareArenaTimed` no devuelve la lista original
de vértices; para localizar el inicio sin reconstruirla, el próximo wrapper puede
obtener `prepareIndexedRowsTimed` una vez, pasar sus listas a `packKnownTimed` y
buscar initialVertex en esa misma lista. Después debe llamar al solver con el
paquete calculado y sumar los contadores. No llamar al constructor de referencia
para recuperar el índice y atribuirle el contador de la nueva ruta.

Después se enlazará la compilación del Program y se simplificará el presupuesto
final. Los dos ejemplos concretos ejecutan el solver, pero NO sustituyen ese
teorema general de composición del coste ni certifican el programa Python.
La corrección lógica previa permanece vigente; no hay que repetirla.

## Persistencia y otros frentes

Los cuatro módulos y lakefile están guardados en GitHub en el commit comprobado.
Este checkpoint y el README son cambios documentales posteriores con [skip ci],
no otra compilación Lean independiente. Los diagnósticos tienen copia descargada
en la conversación; el paquete de evidencia no es un clon autónomo del repositorio.
Los scripts locales de inspección no pertenecen a la implementación Python de tesis.

main permanece sin cambios respecto de 2fb903229edc2ffba8e0e3b33d9468c08a2150bb.
No se fusionó, borró historia ni publicó documentación privada. No se modificó
Python, MAIN_REVISADO.tex ni el ZIP de la tesis, ni se ejecutaron nuevos experimentos
Python o compilaciones LaTeX. Esta nota no sustituye una futura entrega MAIN/PDF.

Fuentes: código 00cabef7631f8f6fd5e409184c1a43e61d4aad58 y ejecución
https://github.com/david-arruga/ATL-LEAN/actions/runs/35347362613 .
