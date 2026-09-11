# Cotejo de fidelidad: tesis revisada y formalización Lean

Fecha: 11 de septiembre de 2026.

## Dictamen

El cotejo del núcleo semántico no ha encontrado una discrepancia en los
CGS admitidos, la interpretación de ATL, las reglas de transición ni la
condición de aceptación. El resultado de Lean corresponde al objetivo
semántico principal de la tesis: construir un ACG que reconoce exactamente
los CGS que satisfacen la fórmula.

No obstante, «Lean ha verificado exactamente toda la tesis» sería una
afirmación excesiva. La formalización usa una presentación por índices y,
en algunos casos, pruebas alternativas. No verifica todavía el algoritmo
lineal del texto ni todos sus lemas intermedios. La identidad entre el
texto y los objetos formales requiere este cotejo humano; no la garantiza
por sí sola la comprobación del núcleo de Lean.

No se han modificado el LaTeX ni los archivos Lean durante este cotejo.

## Fuentes fijadas

- LaTeX: MAIN_REVISADO.tex, cabecera REVIEW v0.19, contenido en
  TESIS_REVISION_v01.zip recuperado en su versión disponible.
- SHA-256 del LaTeX:
  4e017dd983c023308b5d1cd329282d08b20fd8f0b619b67794620fa02cd11d14.
- SHA-256 del ZIP:
  80585eece55a23d5c81708cadf3ca4c40d78f2572fdc0dbe137362f139aa0207.
- Lean: commit c35340abdef33511fea84322d31b47fc22047f3e de
  david-arruga/ATL-LEAN.
- Validación previa de ese código:
  https://github.com/david-arruga/ATL-LEAN/actions/runs/34589956035
  (748 tareas; las auditorías del teorema principal solo muestran
  propext, elección clásica y Quot.sound).

Las referencias por líneas del LaTeX corresponden a este archivo exacto.
Se han cotejado las definiciones y la construcción centrales, y la
estructura de las pruebas relevantes. Esto no constituye una nueva
auditoría de todos los papers citados, experimentos o programas Python.

## Matriz de correspondencia

| Componente | LaTeX revisado | Lean | Evaluación |
| --- | --- | --- | --- |
| CGS | def:CGS, líneas 534–568 | CGS, Move, JointDecision, CGS.InThesisScope | Coincide: proposiciones finitas, agentes finitos y no vacíos, estado inicial, movimientos 1..d con d≥1, transición total determinista. S puede ser infinito; no hay cota uniforme de movimientos. |
| Etiquetado y coaliciones | l(s)⊆P, A⊆Ω | S→P→Prop, Agt→Prop | Representación mediante predicados de los mismos conjuntos. P puede ser un vocabulario finito mayor que el usado por la fórmula, opción admitida en el texto. |
| Estrategias ATL | def:Strategy, 616–636 | Strategy, pathHistory, out_paths | Coincide: funciones sobre historias no vacías de estados, incluido el estado actual. No se ha sustituido perfect recall por estrategias sobre el último estado. La prueba de no vacuidad es un argumento proposicional, no memoria adicional observable. |
| Caminos legales | def:CGS Computation y outcomes | Path y out_paths; out_paths_isSuccessor | Path solo es Nat→S, pero cada camino cuantificado como outcome está obligado a seguir transiciones legales. No se incluyen caminos ilegales en la semántica estratégica. |
| Sintaxis ATL | sec:ATL, 797–851 | ATLForm | Los mismos constructores básicos: constantes, proposición, negación, disyunción, X, G, U. Conjunción y F son abreviaciones. ATL* no forma parte del teorema. |
| Semántica X | Existe estrategia y todos sus outcomes cumplen en 1 | models.ax usa un movimiento inicial | Diferencia de definición resuelta por models_ax_iff_strategy. Su prueba usa extensión de todo sucesor permitido a un outcome infinito. |
| Semántica G/U | Una estrategia; todos sus outcomes; G incluye 0 y U permite testigo 0 | models.ag y models.au | Coincidencia directa. En U el testigo puede depender del outcome: no se ha cambiado ∀path∃i por ∃i∀path. |
| Normalización | def: ATL Normal Form, 903–922 | Form, normalize, negate | Coincide: De Morgan, eliminación de dobles negaciones, normalización recursiva de argumentos y mantenimiento de la negación estratégica externa. normalize_correct y negate_correct prueban preservación de verdad. |
| Átomos ACG | def:acg-revised y def:acg-run-revised | StrategicAtom y acgAtomCoverage | Coinciden silent, box y diamond, incluidos testigos independientes por átomo, etiquetas repetidas y cobertura sin prohibir hijos adicionales. |
| Árboles | def:Tree, 365–381 | RunTree, RunBranch | Coinciden raíz, cierre por padres y hermanos anteriores. Lean extiende label fuera del dominio; esas etiquetas no intervienen en la validez ni en las ramas. |
| Aceptación | Inf(q)∩B≠∅; toda rama infinita; ramas finitas legales permitidas | acceptingACGRun, buchiCondition | Coincide para Q finito. buchi_iff_recurrentState_of_fintype prueba la equivalencia entre ambas expresiones de Büchi. No se usa co-Büchi en el compilador principal. |
| Evaluación inicial y local | q,s arbitrarios; q0,s0 en el teorema | finite_correct, compile_correct, compile_accepts_iff | Se demuestra la equivalencia desde cualquier índice y estado; el enunciado inicial se obtiene particularizando. |
| Juego de aceptación | prop:acg-run-game, rondas con intermediarios | ACGGamePos, acgE, acgBuchiSet | Mismo orden de decisiones. Hay diferencias de codificación explicadas abajo, con equivalencia formal a ejecuciones. |
| Complejidad | prop:acg-linear-construction, def:acg-cost-model | compile_linear_states | Solo está formalizada la cota de estados, además de una cota de tamaño de normalización. No está formalizado el tiempo del constructor del texto. |

## Comprobación completa de las transiciones principales

Referencia: def:atl-acg-main, líneas 2041–2089;
ATLCompilation.deltaSpec, líneas 159–174.

Escribimos ε(χ) por el átomo silencioso, box_A(χ) y diamond_A(χ).
Sea g=⟨⟨A⟩⟩Gψ y h=⟨⟨A⟩⟩(ψ₁ U ψ₂); ~ es negación normalizada.

| Estado | Regla cotejada en ambas fuentes |
| --- | --- |
| ⊤ / ⊥ | Transición ⊤ / ⊥. |
| p / ¬p | Prueba de pertenencia / no pertenencia al etiquetado actual. |
| ψ₁∧ψ₂ | ε(ψ₁) ∧ ε(ψ₂). |
| ψ₁∨ψ₂ | ε(ψ₁) ∨ ε(ψ₂). |
| ⟨⟨A⟩⟩Xψ | box_A(ψ). |
| ¬⟨⟨A⟩⟩Xψ | diamond_(Ω\\A)(~ψ). |
| g | ε(ψ) ∧ box_A(g). |
| ¬g | ε(~ψ) ∨ diamond_(Ω\\A)(¬g). |
| h | ε(ψ₂) ∨ (ε(ψ₁) ∧ box_A(h)). |
| ¬h | ε(~ψ₂) ∧ (ε(~ψ₁) ∨ diamond_(Ω\\A)(¬h)). |

B contiene exactamente G positivo y U negativo. buchiSpec implementa
esas dos formas; finite_buchi_label conserva la pertenencia al pasar
a índices. No se ha encontrado una inversión de polaridad ni una
negación adicional en estas reglas.

Para box_A el orden es ∃movimiento_A ∀movimiento_complementario.
Para diamond_A es ∀movimiento_complementario ∃respuesta_A.
Por tanto, al negar una capacidad de A se debe usar diamond_(Ω\\A).
Esto se respeta en los tres casos estratégicos negativos. La respuesta
no se convierte en una estrategia simultánea independiente del adversario.

Los pasos ε conservan el estado del CGS, pero sus estados del autómata
sí cuentan para Büchi. Tanto el árbol como el juego formalizado respetan
esta distinción. No se identifica profundidad de ejecución con tiempo CGS.

## Diferencias de presentación: cuáles están justificadas y cuáles faltan

### Estados por fórmulas frente a índices

El texto semántico usa Q=cl(φ); Lean usa Fin(length(closureCandidates φ)).
Cada índice tiene una etiqueta candidateLabel. La lista admite duplicados
y retiene las continuaciones next históricas, también cuando la entrada
temporal tiene signo negativo.

Ya están demostradas las tres obligaciones estructurales esenciales:

- finite_initial_label: la etiqueta del índice inicial es φ.
- finite_delta_labels: proyectar destinos de la transición indexada
  recupera exactamente deltaSpec de su etiqueta.
- finite_buchi_label: el bit Büchi coincide con el de la etiqueta.

También se demuestra cierre de destinos y que el valor por defecto de
stateIndex no se utiliza en los átomos de transición. finite_correct
prueba corrección incluso en índices duplicados.

El cotejo por constructores coincide con la clausura descrita en
def:atl-tree-closure. Sin embargo, no se ha localizado un objeto formal
independiente que defina esa clausura como el MENOR conjunto con las
reglas del LaTeX, acompañado de la igualdad con la imagen de candidateLabel.
Tampoco se ha localizado el teorema general de proyección/levantamiento
de ejecuciones del lema lem:acg-indexed-equivalence aplicado a un segundo
autómata sobre ese subtipo de fórmulas.

Esto es un pendiente de identificación formal de presentaciones, no un
contraejemplo a la corrección del autómata indexado ya probado. Es la
mejora más directa para reforzar la palabra «exactamente».

### El índice de Lean no es todavía el constructor eficiente del texto

En las líneas 2180–2370 el LaTeX describe registros por ocurrencias,
referencias a hijos, máscaras de coalición y transiciones simbólicas
con coste constante por constructor.

Lean almacena una lista de fórmulas y utiliza memberIndex/stateIndex con
elección clásica de un índice cuya etiqueta coincide. El índice inicial
tampoco se fija necesariamente como el primer registro: se prueba que
su etiqueta es la correcta.

Por tanto, no es la implementación literal del algoritmo por ocurrencias
del texto. Su corrección semántica y tamaño lineal no justifican atribuirle
tiempo O(n). La futura prueba de coste debe referirse a un constructor
efectivo, con su propia relación con este autómata.

### Juego expandido y opciones de rendición

Lean añade aristas voluntarias al sumidero perdedor del jugador que las
elige, incluso cuando hay movimientos normales. El LaTeX describe
terminaciones y su conversión en sumideros, sin enumerar esas rendiciones
voluntarias. Además, la segunda elección estratégica se representa por
el estado resultante y la existencia de un movimiento que lo produce.

No son arenas literalmente idénticas. La correspondencia formal
history_iff_run y acg_positional_iff_run_from demuestra, para la arena
de Lean, la misma aceptación por ejecuciones que define el texto.
Las aristas adicionales no proporcionan victorias nuevas al jugador
que se rinde; la extracción excluye los sumideros perdedores alcanzables
bajo una estrategia ganadora.

Para una documentación exacta de la implementación formal, conviene
añadir al texto una nota sobre esa totalización o un lema separado de
equivalencia entre las dos arenas. No hace falta cambiar las reglas ACG
para resolver esta diferencia.

### Vocabulario de proposiciones

La tesis toma AP(φ) como vocabulario mínimo y permite vocabularios mayores
con proyección. Lean toma un tipo P finito suministrado y lee únicamente
las proposiciones de la fórmula. El cotejo coincide con la variante de
vocabulario mayor. Un lema explícito de invariancia al proyectar etiquetas
mejoraría la trazabilidad; no se ha identificado aquí tal lema general.

## Lo demostrado no es una transcripción literal de todas las pruebas

La inducción fuerte sobre el tamaño de la fórmula y los casos semánticos
se conservan en finite_correct. No se presupone corrección de la propia
autocontinuación al aplicar la hipótesis inductiva a sus argumentos.

Sin embargo, hay diferencias en los argumentos:

- Until positivo: el LaTeX usa rangos naturales de etapas de alcanzabilidad.
  finite_until_complete conserva una estrategia residual en UntilPosition
  y demuestra accesibilidad de UntilContinuation. Una cadena infinita
  produciría un outcome de la misma estrategia que nunca cumple el objetivo.
  Es la alternativa de mantener perfect recall que el propio texto permite
  al final de completeness, no una reinicialización en cada estado.
- Globally negativo: el LaTeX usa rangos para forzar un fallo eventual.
  finite_neg_globally_complete razona por contradicción: su región de
  no aceptación permitiría sostener el globally positivo, contradiciendo
  la hipótesis. La construcción finita de subejecuciones y la dualidad
  de un paso justifican el argumento.
- El cierre posicional posterior construye un certificado de rangos en
  el JUEGO de aceptación. Esos rangos no son automáticamente los r_e
  sobre estados CGS del lema lem:completeness-ranks.

Conclusión: las pruebas de Lean acreditan soundness y completeness de
la construcción formalizada. No acreditan, por el mero hecho de acabar
en el mismo teorema, cada afirmación auxiliar o cada paso de la prueba
impresa. El lema de rangos de eventualidades y la prueba de coste deben
identificarse y formalizarse separadamente si se desea certificar también
esas demostraciones concretas.

## Límites del dictamen y próximos pasos

No se ha encontrado un error semántico en el núcleo cotejado que exija
corregir ahora delta, B, la semántica ATL o las hipótesis CGS.

Para completar la trazabilidad formal recomiendo, en este orden:

1. Definir la clausura declarativa del texto y probar que es la imagen
   de closureCandidates; construir el ACG sobre ese subtipo de fórmulas.
2. Probar su equivalencia por ejecuciones con finiteAutomaton mediante
   candidateLabel. Así el teorema podrá enunciarse directamente sobre
   la presentación matemática del LaTeX.
3. Documentar las convenciones de totalización y las pruebas alternativas.
   Si se pretende verificar cada lema del texto, formalizar expresamente
   los que la prueba actual evita, en lugar de darlos por demostrados.
4. Implementar y verificar el constructor simbólico por ocurrencias y
   su modelo de coste, conservando separado el coste de preprocesamiento.

No quedan cubiertos por compile_accepts_iff: el algoritmo Python, los
experimentos, la no vacuidad/satisfacibilidad mediante un algoritmo,
ATL*, la determinación uniforme de ambos jugadores en toda arena, la
novedad histórica o la fidelidad de todas las exposiciones bibliográficas.
Las afirmaciones generales del abstract y las conclusiones sobre esos
temas no deben presentarse como certificadas por Lean.


## Actualización posterior: clausura identificada formalmente

Se ha resuelto el pendiente de clausura descrito en esta auditoría:
DeclarativeClosure, definida independientemente de la enumeración como
intersección de todos los conjuntos que cumplen ClosureRules, coincide
con pertenencia a closureCandidates. formulaProjection_surjective
identifica su imagen completa, y formulaState_finite demuestra finitud.

También existe ya formulaAutomaton sobre el subtipo FormulaState de esa
clausura. formulaAutomaton_initial, formulaAutomaton_transition y
formulaAutomaton_buchi prueban la correspondencia estructural con
finiteAutomaton. Sigue pendiente el transporte global de ejecuciones
aceptantes en ambas direcciones. Las diferencias entre pruebas del texto
y pruebas Lean, y la obligación de coste, conservan su alcance anterior.

Validación: commit a3f4e9091ae4c35d58542c5be21005b8407c143e.
https://github.com/david-arruga/ATL-LEAN/actions/runs/34597318496
Trabajo 103256005468: lake build correcto (748 tareas).
Las nueve auditorías nuevas #print axioms no contienen sorryAx ni
axiomas matemáticos heredados. Las tres primeras (cierre, minimalidad
y equivalencia de clausura) solo usan propext; las seis restantes
usan propext, Classical.choice y Quot.sound.
Los ajustes de compilación explicitaron la elección clásica al convertir
destinos y la colocación sintáctica del comentario correspondiente.
No cambiaron los enunciados ni sus hipótesis.


## Actualización posterior: equivalencia global de ejecuciones cerrada

formula_indexed_run_iff demuestra ya la equivalencia entre las ejecuciones
aceptantes de formulaAutomaton y finiteAutomaton desde las raíces declaradas.
La prueba transporta árboles completos en ambas direcciones, sin usar ATL
como intermediario ni presuponer igualdad de lenguajes.

La proyección usa formulaProjection. El transporte inverso usa
formulaEmbedding, un representante fijo por fórmula. Se ha probado que
preserva transiciones, raíz y Büchi, aprovechando que los destinos del
compilador ya utilizan esos mismos representantes. Por ello se conserva
el árbol sin necesitar copias de ramas. Esta simplificación no se deduce
de una mera sobreyectividad ni se atribuye al algoritmo eficiente pendiente.

formulaAutomaton_correct da corrección en cualquier estado de la clausura.
formula_compile_run_correct y formula_compile_accepts_iff expresan el
resultado para cualquier entrada ATL normalizada por normalize y CGS del
alcance, por ejecuciones y por aceptación posicional respectivamente.

Queda resuelta la diferencia de representación semántica identificada
en el dictamen inicial. Permanecen las diferencias de pruebas del texto
y el algoritmo efectivo/coste. El LaTeX no se ha reescrito en esta etapa.

Validación: commit 66749836d5e0e52604077b787358ac27c4e5a897.
https://github.com/david-arruga/ATL-LEAN/actions/runs/34599115794
Trabajo 103261832581: lake build correcto (748 tareas).
Las 13 auditorías nuevas #print axioms no incluyen sorryAx ni axiomas
matemáticos heredados. relabelRun_accepting no depende de axiomas;
las otras 12 usan propext, Classical.choice y Quot.sound.
El único ajuste de elaboración explicitó los índices de la raíz antes
de simplificar stateIndex; no se modificaron los enunciados ni hipótesis.
