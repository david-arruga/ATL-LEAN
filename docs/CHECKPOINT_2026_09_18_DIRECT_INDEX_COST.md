# Continuidad — arena directa y coste de indexación (18/09/2026)

## Versiones y resultado

Repositorio: `david-arruga/ATL-LEAN`; rama: `codex/lean-baseline`.
Base del bloque: `432cd941c6f28f6d568d2779e14f376fae5ef08d`.
Código y configuración comprobados: `5c70490277ade093fe9479cdd208409ee99e9be3`.
GitHub Actions: ejecución `35331180857`, trabajo `105555636699`, intento 1.
Resultado consultado: `completed / success`; finalización: 18/09/2026,
09:48:28 UTC. El log informa `Build completed successfully (864 jobs)`.

Este bloque cierra la corrección de una ruta alternativa de adyacencia y el
coste de REINDEXAR FILAS YA PREPARADAS. No cierra todavía el coste completo
de construir la arena ni la suma instrumentada de todo el model checker.

## Cambios guardados

- `ACGFiniteDirectSuccessors.lean`: se completan las pruebas de pertenencia
  de las listas de sucesores existentes mediante conmutatividad de disyunciones.
  No cambian las definiciones del enumerador.
- `ACGFiniteDirectAdjacency.lean`: se reparan las pruebas del índice inverso,
  pertenencia a listas con pruebas adjuntas e inyectividad. No cambia el
  constructor directo que ya figuraba en la rama.
- `ACGFiniteDirectSolver.lean`: nuevo enlace con la cadena de corrección.
- `ACGFiniteDirectIndexCost.lean`: nuevas funciones instrumentadas, pruebas
  de igualdad de valores y cotas para búsquedas/indexación de listas preparadas.
- `lakefile.toml`: los cuatro módulos son bibliotecas y objetivos explícitos.
  Se mantienen todos los objetivos anteriores; se elimina un duplicado
  accidental introducido durante este bloque.

Los módulos centrales anteriores, el constructor por barrido, el solver y el
certificado ATL previo permanecen sin cambios. La ruta directa es adicional;
no se sustituye silenciosamente la representación del certificado anterior.

## Corrección de la ruta directa

`directArena_eq` demuestra igualdad de las arenas matemáticas representadas:
mismos índices, propietarios y conjuntos de sucesores. Las listas pueden
estar ordenadas de otra manera; NO se demuestra igualdad de los registros de
adyacencia ni del número concreto de operaciones de dos ejecuciones FIFO.

`direct_solveMask_bit_eq` transporta la corrección ya probada del solver:
cada bit coincide con el obtenido mediante la adyacencia anterior.
`directSuccRow_length_eq` y `direct_edgeCount_eq` preservan las cardinalidades.

`direct_atl_solveMask_iff_models` conecta la ruta directa, en el MISMO índice
inicial concreto, con `models C C.s0 f`. `direct_atl_timed_certificate` reúne
esa equivalencia y la cota de solver `600*(n*m)`, con n y m de la arena anterior.
No se repiten las pruebas de aceptación ni se añaden hipótesis semánticas.
La especialización ATL conserva el puente lógico `encodedProgram`; esto no
convierte coaliciones arbitrarias de tipo Prop en una entrada computable.

## Instrumentación y cotas verificadas

`ListIndex.idxOfTimed` realiza la búsqueda con parada temprana.
`ListIndex.mapIndicesTimed` busca cada destino de una fila y construye sus
índices naturales; `ListIndex.indexRowsTimed` procesa la lista de filas.
Sus componentes de valor se demuestran iguales a los resultados de `idxOf`
y de los correspondientes recorridos de listas, no a un resultado postulado.

`reindex_row_value` y `reindex_all_value` identifican los resultados con las
filas de `directAdjacency`. `reindex_row_indices_valid` prueba que los índices
calculados están dentro de rango: no se usa una posición por defecto para un
sucesor válido. `structuralRows_mass` y `direct_edgeCount_eq` enlazan el número
de entradas realmente indexadas con el contador de aristas del solver.

Para n = `ArenaSize C p E letter`, m = `edgeCount (adjacency C p E letter)`:

```text
reindex_all_bound:   coste <= 1 + 4*n + m*(4 + (k+3)*n)
initial_lookup_bound: coste <= 1 + (k+3)*n
```

`initial_lookup_value` relaciona la búsqueda instrumentada con `initialIndex`.
La consulta inicial se contabiliza separadamente, no se declara gratuita.

k es el precio abstracto de UNA consulta booleana de igualdad. Los recorridos,
constructores de listas e incrementos tienen presupuestos explícitos. NO se
ha demostrado una implementación de igualdad constante para Vertex ni una
cota de tiempo físico, costes en bits, asignación, pila o recolector de basura.
Para agentes variables siguen vigentes los factores de representación previos.

## Comprobaciones efectivamente realizadas

Se ejecutó `lake build` en GitHub Actions con Lean 4.33.1 y las dependencias
fijadas del repositorio. Fue una compilación con cachés; los módulos ya
construidos pueden aparecer como Replayed. No se presenta como reconstrucción
limpia de todas las dependencias ni como un benchmark del algoritmo.

Se leyeron 30 salidas explícitas de `#print axioms`: cinco en DirectSuccessors,
seis en DirectAdjacency, seis en DirectSolver y trece en DirectIndexCost.
Sus dependencias están contenidas en `propext`, `Classical.choice`, `Quot.sound`.
No aparece `sorryAx` en esas consultas. No se añadieron sorry ni axiomas propios.

El módulo de coste incluye cinco ejemplos comprobados con `by decide`:
lista vacía, coincidencia inicial con duplicado, búsqueda ausente, coincidencia
final e indexación de varias filas. No sustituyen los teoremas universales.

Las ejecuciones anteriores `35329337362`, `35329928605` y `35330605328`
fallaron durante la integración; se leyeron sus registros y se corrigieron las
pruebas de listas y el enlace de nombres. No se cuentan como verificaciones
exitosas de todo el bloque. La evidencia final es la ejecución indicada arriba.

No se ejecutaron `lake test`, `lake lint`, `mk_all-check`, verificadores externos
ni la acción independiente `axiom-audit`. Persisten advertencias históricas.
La lectura de las consultas explícitas indicadas sí se realizó. Docgen se omite
en esta rama; no se ha publicado documentación privada.

## Pendientes y siguiente paso

El coste probado recibe la lista de vértices y las filas estructurales YA
MATERIALIZADAS. No cobra su generación/eliminación de duplicados, la consulta
de posiciones fuente, los vectores de propietarios/Büchi ni el empaquetado en
vectores. El coste del solver sigue siendo una fase distinta ya verificada.

Siguiente bloque concreto: instrumentar la generación de listas estructurales
que alimenta esta interfaz. Debe incluir el barrido de `supportAtomList`, la
generación de respuestas de movimientos y las eliminaciones de duplicados;
después completar la enumeración de vértices y el empaquetado. Los costes de
igualdad, transición y etiquetado deben delimitarse o justificarse, no ocultarse.
Finalmente se compondrán preparación, indexación, consulta inicial y solver.

La ruta directa evita el filtro sobre todos los destinos de cada fila, pero
mantiene búsquedas lineales, barridos globales de átomos y deduplicación.
No se afirma que todo el constructor sea lineal o más rápido en toda entrada.
No se atribuyen las constantes de la arena reducida escrita a esta arena
expandida, ni se elimina sin prueba el factor `2^|Agt|`.

## Persistencia y continuidad entre frentes

Código y configuración quedan guardados en GitHub, no solo en el entorno.
Este checkpoint y su enlace en README son cambios documentales posteriores
con `[skip ci]`; no se les atribuye otra compilación Lean independiente.
El cierre anterior del certificado instrumentado sigue vigente; se supera
únicamente su nota sobre la ruta directa presente pero aún no integrada.

`main` conserva `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.
No se fusionó, borró historia ni modificó el repositorio Python.
No se hicieron nuevos experimentos Python. MAIN_REVISADO.tex y el ZIP de la
tesis no se modificaron ni se compiló LaTeX. Una nota de continuidad no es
una revisión del documento de tesis ni un PDF actualizado.

Fuentes: commit `5c70490277ade093fe9479cdd208409ee99e9be3` y ejecución
https://github.com/david-arruga/ATL-LEAN/actions/runs/35331180857 .
