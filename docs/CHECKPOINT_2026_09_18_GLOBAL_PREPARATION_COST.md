# Continuidad — preparación global de vértices y filas indexadas (18/09/2026)

## Versiones y comprobación

Repositorio privado: `david-arruga/ATL-LEAN`; rama: `codex/lean-baseline`.
Base: `1d6a7cc3604829128be72b70420954d85b7f40f8`.
Código y configuración comprobados: `f4ffa12f22a9e6716f5a4982d62f363dac70d83d`.
Lean: `leanprover/lean4:v4.33.1`, con las dependencias fijadas del repositorio.
GitHub Actions: ejecución `35342254990`, trabajo `105590608792`, intento 1.
Resultado consultado: `completed / success`, finalizado el 18/09/2026 a las
12:02:09 UTC. Pasaron el build principal y el diagnóstico incremental.

Este bloque cierra una función compuesta que construye la lista canónica de
vértices, prepara TODOS sus trabajos locales, genera/deduplica sus filas e
indexa sus destinos. También prueba una cota de su contador. La entrada es
un Program ya compilado, Listing y la letra booleana: no una lista de vértices
o filas ya construidas. Todavía NO produce los vectores de propietarios/Büchi,
NO empaqueta Adjacency y NO ejecuta el solver dentro de esta función.

## Cambios de código

Cinco archivos nuevos, en la raíz y como objetivos explícitos de lake build:

| Archivo | Contenido |
|---|---|
| ACGFiniteGlobalCostPrimitives.lean | Productos y concatenaciones instrumentados; cota de una lista de movimientos por moveVolume. |
| ACGFiniteGlobalEnumeration.lean | Todas las familias de vértices, orden canónico, caché compartida de átomos y deduplicación global. |
| ACGFiniteGlobalEnumerationCost.lean | Cotas de cada familia y del constructor global de vértices. |
| ACGFiniteGlobalRowsCost.lean | Preparación de todos los trabajos/fuentes y composición con generación de filas e indexación. |
| ACGFiniteGlobalRowsRegression.lean | CGS concreto con un agente/estado/acción y comprobaciones del constructor completo. |

La comparación base -> código comprobado contiene únicamente esos cinco
archivos y lakefile.toml. No cambia módulos anteriores del compilador, arena,
indexador, solver ni sus pruebas semánticas. Tampoco cambia el workflow en este
bloque. La instrumentación es adicional, no una sustitución silenciosa de la
implementación original. Los cierres anteriores siguen vigentes.

## Qué ejecuta y qué demuestra

prepareVerticesTimed construye programStatesTimed una vez, genera los átomos
a partir de esos mismos estados y comparte ambas listas entre las familias.
Construye vértices de estado, soporte, átomo, elección box/diamond y sumideros,
concatena las familias y ejecuta dedupTimed sobre el resultado calculado.
Devuelve tanto la lista de vértices como la caché de átomos.

prepareJobTimed cubre los nueve casos de fila. Calcula los soportes en las
fuentes de estado, reutiliza la caché en las fuentes de soporte y consulta los
movimientos correspondientes en los casos estratégicos. prepareJobsTimed
recorre directamente la lista de vértices. No construye un finRange de fuentes
ni busca repetidamente cada fuente mediante vertexAt. El finRange que aparece
en canonical_jobs_eq_native pertenece a la prueba de correspondencia de orden,
no al cuerpo ejecutable de esta etapa.

prepareIndexedRowsTimed entrega esos trabajos y vértices realmente calculados
a rowsThenIndexTimed, que genera las filas y ejecuta el indexador anterior.
La salida es IndexedRows, con listas vertices y rows : List (List Nat).

Garantías principales:

- prepareVerticesTimed_vertices: igualdad EXACTA con vertexList, incluido orden.
- prepareVerticesTimed_atoms: igualdad con el universo completo atomCodeList.
- prepareVerticesTimed_nodup: la lista final de vértices no tiene duplicados.
- prepareIndexedRowsTimed_rows: igualdad exacta con las filas de directSuccRow
  proyectadas por Fin.val, en el mismo orden de fuentes y destinos.
- prepareIndexedRowsTimed_valid: todos los índices producidos están en rango.
- global_rows_certificate: reúne igualdad de vértices, igualdad de filas y
  cota del contador para la MISMA llamada con los MISMOS datos de entrada.

No se repiten soundness/completeness, equivalencia de aceptación ni corrección
del solver. La igualdad con la ruta directa conserva su enlace previo con esas
pruebas. El empaquetado futuro deberá consumir estas listas calculadas, no
volver a ejecutar el constructor antiguo y atribuirle este contador.

## Coste y frontera de entrada

AccessPrices asigna precios abstractos moveQuery, flipQuery y vertexEq.
moveQuery es el cargo de UNA llamada a la función externa E.moves. No es una
cota demostrada para cualquier implementación de esa función. La generación
o lectura de Listing, sus máscaras y sus tablas/listas de movimientos queda
fuera del contrato de entrada actual. Todos los recorridos de las listas de
movimientos DEVUELTAS se contabilizan. No se supone ni demuestra tiempo de
máquina constante para un generador arbitrario de movimientos.

Los otros precios de preparación, igualdad, resultado y pertenencia conservan
su significado abstracto anterior. Los constructores de tamaño fijo comparten
cargas útiles. No se prueban tiempo físico, costes en bits, memoria/pila,
recolector de basura o equivalencia de trazas del backend Lean/mathlib.

La caché global de átomos se construye una vez y se entrega también a los
trabajos de las filas. A diferencia de supportRowTimed del bloque local, no
se regenera para cada soporte. Los soportes de transiciones de estado pueden
calcularse de nuevo al preparar sus trabajos; ambos cálculos están cobrados.
No se afirma una caché de soportes que el código no implementa.

Sea r = p.store.next, q = 2*r, c = E.coalitions.length, s = E.states.length,
T = moveVolume C E, a = q*(1+2*c). Una cota usada para el tamaño de la lista
ANTES de la deduplicación global es:

```text
L = q*s + (2*q)*s + a*s + (T*c*q)*s + (T*c*q)*s + 2
```

listing_moves_le_volume deriva que toda lista E.moves A s tiene longitud <= T,
sin añadir una hipótesis semántica. Esta sustitución es conservadora, no una
cota optimizada de la construcción. vertexBudget incluye las cotas explícitas
de estados de programa, átomos, todas las familias y concatenaciones, más
D(vertexEq,L), donde D(k,d)=1+4*d+(k+3)*d*d es la cota de dedupTimed anterior.
No se sustituye L por el número de vértices distintos que sobreviven.

Para n = ArenaSize y m = edgeCount de la adyacencia canónica anterior:

```text
C(prepareIndexedRowsTimed) <= V + P + J + I(n,m,k) + 3
V = vertexBudget prep access r T c s
P = 1 + (programSupportBudget prep r + moveQuery + flipQuery + 5)*n
J = jobsBudget de los trabajos canónicos, ya demostrado en el bloque de filas
I(n,m,k) = 1 + 4*n + m*(4+(k+3)*n)
```

El enunciado exacto está en prepareIndexedRowsTimed_bound/globalRowsBudget.
V, P, J e I son presupuestos demostrados, no un coste real postulado en el
lado derecho. Las enumeraciones de la especificación del presupuesto no son
cálculos ejecutados gratis por el algoritmo. J retiene tamaños de las listas
locales antes de deduplicar; aún debe simplificarse junto con el resto para
una presentación global solo en tamaños de entrada y precios.

Se conserva el universo completo c=2^|Agt|. No se cambia al universo de átomos
usados ni se atribuyen las constantes o el O(qT) del constructor escrito a esta
implementación expandida. Afinar y comparar las cotas sigue siendo distinto
de probar la cota conservadora del contador.

## Evidencia de verificación

Artefacto privado lean-development-diagnostics: ID 10545865223, ejecución
35342254990. Retención de siete días; caducidad informada 25/09/2026.
Se descargó el ZIP y se examinaron:

```text
commit.txt: f4ffa12f22a9e6716f5a4982d62f363dac70d83d
exit-code.txt: 0
lake-build.log: Build completed successfully (1086 jobs).
```

SHA-256 del ZIP original:
5884f7a766d777d45f208dff80bcc3997fdc24e0a9211802e22dfd3c9015a5ab

El log capturado corresponde al SEGUNDO lake build incremental. Los cinco
módulos aparecen como Replayed en él. Se verificó por separado el éxito del
paso principal en el estado del trabajo. No se presenta como reconstrucción
limpia de dependencias ni como un benchmark del algoritmo.

Se examinaron las 34 consultas explícitas de axiomas de los módulos nuevos:
7 + 6 + 10 + 10 + 1. Todas sus dependencias están contenidas en propext,
Classical.choice y Quot.sound; ninguna contiene sorryAx o axiomas propios.
El script de inspección comprueba también listas de axiomas multilínea,
identidad del commit, código de salida, número de consultas y ausencia de
líneas de error. Es procesamiento de evidencia, no otro verificador de Lean.

Se compilaron nueve ejemplos: una concatenación concreta, dos comprobaciones
locales por rfl y seis comprobaciones por decide del constructor global.
El CGS concreto tiene un agente, un estado y una acción local. Para el programa
literal se obtienen 23 vértices, 23 filas y 40 entradas de arista; se comprueban
ambas letras booleanas y los límites de los índices. La letra false es un dato
estructural alternativo: no se afirma que represente el etiquetado True de ese
modelo. Estos ejemplos NO ejecutan el solver ni prueban satisfacción ATL;
complementan los teoremas generales de construcción, no los sustituyen.

Los intentos anteriores fallaron al integrar una prueba de producto, un nombre
reservado, dos pruebas de trabajos y los datos dependientes del ejemplo.
Se leyeron sus diagnósticos y se corrigieron. Los mensajes provisionales con
sorryAx de esos builds fallidos no son evidencia de verificación. Se conserva
el historial; no se retiraron pruebas para conseguir un build satisfactorio.

No se ejecutaron lake test, lake lint, mk_all-check, verificadores externos ni
la acción independiente axiom-audit. Persisten advertencias de estilo e
instancias sin usar. Docgen quedó omitido en la rama de desarrollo.
No hubo compilación Lean local: los builds fueron en GitHub Actions.

## Continuidad y siguientes obligaciones

El pendiente anterior de preparar vértices, fuentes y todos los trabajos queda
cerrado bajo el contrato explícito Program+Listing+letra y los precios abstractos.
La construcción de Listing a partir de datos brutos no queda cubierta por ello.

Siguiente bloque: construir propietarios y máscara Büchi y empaquetar las filas
calculadas como Adjacency con dimensiones coherentes. Debe compartir los datos
ya calculados, conservar orden/identidad y cobrar recorridos/conversiones.
Después componer búsqueda inicial y solver con esa MISMA entrada, y enlazar
la compilación del Program sin recomputaciones no contabilizadas.

Quedan la composición total y la presentación/simplificación de su cota en
tamaños de entrada; justificar precios para implementaciones concretas sería
una obligación adicional al modelo abstracto. No cambiar el alcance matemático
ni ocultar factores de coaliciones, duplicados o preparación de datos.

## Persistencia y otros frentes

Los cinco módulos y lakefile están guardados en GitHub en el commit comprobado.
Este checkpoint y el README son cambios documentales posteriores [skip ci],
no otra compilación. Los diagnósticos tienen una copia descargada en esta
conversación; el paquete de evidencia no es un clon autónomo del repositorio.
Los scripts locales de inspección procesan logs y no pertenecen a la
implementación Python de la tesis.

main conserva 2fb903229edc2ffba8e0e3b33d9468c08a2150bb. No se fusionó, borró
historia ni publicó documentación privada. No se modificó el repositorio Python,
MAIN_REVISADO.tex o el ZIP de la tesis; no se ejecutó LaTeX ni experimentos Python.
Una nota de continuidad no sustituye la futura entrega del MAIN/PDF actualizado.

Fuente primaria: commit f4ffa12f22a9e6716f5a4982d62f363dac70d83d y
https://github.com/david-arruga/ATL-LEAN/actions/runs/35342254990 .
