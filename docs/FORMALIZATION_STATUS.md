# Estado de la formalización

## Situación actual: equivalencia semántica por ejecuciones y por juegos históricos y posicionales

compile_correct demuestra Correct f (compile f) para toda fórmula ATL,
sin restricción de anidamiento temporal, en los CGS del alcance acordado.
La cota lineal de estados también está probada.

ACGHistoryRun.history_iff_run establece ejecución aceptante <->
victoria histórica para ACG con agentes finitos, sin exigir finitud de
estados del CGS ni del autómata.
acg_history_iff_positional_from y acg_positional_iff_run_from añaden el
enlace POSICIONAL cuando el autómata tiene finitos estados. Los estados
del CGS pueden seguir siendo infinitos.

ATLCompilation.compile_positional_correct demuestra la equivalencia
con satisfacción ATL desde cualquier estado.
ATLCompilation.compile_accepts_iff cierra, para el predicado original:
AcceptsCGS C (compile f).automaton <-> models C C.s0 f.
Por tanto, la parte semántica del teorema principal está demostrada en
Lean para el compilador y las definiciones del repositorio, con el alcance
de CGS explícito. AcceptsCGS conserva su definición POSICIONAL original.

El paso nuevo construye un certificado de progreso desde la región
históricamente ganadora en una arena de ramificación finita. Su existencia
ya NO se deja como hipótesis. No se usa un axioma de determinación posicional.
No se afirma aquí la determinación uniforme de ambos jugadores en toda arena.

Cotejo manual del núcleo con MAIN_REVISADO.tex v0.19 realizado:
ver THESIS_LEAN_FIDELITY_AUDIT.md. No se detectó discrepancia en alcance,
semántica ATL, delta ni Büchi. Esto no es una certificación literal de
cada lema del texto: hay pruebas alternativas y diferencias de índices.

La clausura declarativa ya está identificada con la imagen de los índices:
declarativeClosure_iff_candidates y formulaProjection_surjective.
Se ha construido formulaAutomaton con estados FormulaState y probado
la proyección de raíz, transición y Büchi. El enlace GLOBAL de ejecuciones
está cerrado por formula_indexed_run_iff, mediante transporte en ambas
direcciones. formula_compile_accepts_iff enuncia el teorema directamente
sobre el autómata de fórmulas de la clausura declarativa.

La pasada LaTeX acordada está cerrada en v0.25: se conservan pruebas escritas
alternativas, justificadas y distinguidas de los lemas formalizados literalmente.

Pendientes: constructor ejecutable global y su enlace con la semántica;
tratamiento del material y axiomas heredados fuera de las pruebas auditadas;
y demostración algorítmica del tiempo de construcción O(|f|).
La cota lineal de estados no sustituye esa demostración temporal.
Tampoco la compilación satisfactoria acredita por sí sola la fidelidad
del modelo Lean al texto de la tesis.

Las secciones siguientes conservan el historial: sus pendientes locales
deben leerse junto con las etapas posteriores que los resuelven.

## Referencia y alcance

La referencia matemática acordada es MAIN_REVISADO.tex, revisión v0.25,
incluida en TESIS_REVISION_v01.zip. El PDF antiguo no es la referencia de las
pruebas de soundness y completeness. Este registro no sustituye el LaTeX ni
afirma que toda la tesis esté formalizada.

El trabajo se mantiene en codex/lean-baseline; main se conserva.
Centraltheorem fue eliminado por el autor y no debe recuperarse.
Centraltheorem2 sigue siendo material previo pendiente de revisión.

## CGS.lean

Se conservan las definiciones de movimientos, decisiones conjuntas, CGS,
movimientos de coalición, resultados, estrategias sobre historias y
contramovimientos.

CGS.InThesisScope expresa finitud de proposiciones y agentes y no vacuidad
de agentes. No se exige finitud de estados. El estado inicial ya garantiza
que hay estados y num_moves_pos garantiza al menos un movimiento local.
Este predicado no se ha incorporado todavía a los teoremas globales:
habrá que exigir las hipótesis necesarias explícitamente.

Resultados demostrados:

- restrict_combine_left y restrict_combine_right: combinar movimientos y
  restringir recupera los movimientos originales.
- combine_restrictions: las dos restricciones reconstruyen una decisión.
- coalitionMove_has_extension: todo movimiento de coalición admite extensión.
- moveOutcome_iff_complement: equivalencia entre resultados y combinaciones
  con movimientos del complemento.
- moveOutcome_nonempty y successor_exists: existencia de resultados y sucesores.
- emptyCoalitionMove_unique, emptyCoalition_outcome_iff y
  fullCoalition_outcome_iff: casos extremos de coaliciones.
- goranko_van_drimmelen: dualidad de un paso, sustituyendo el sorry original.

defaultMove, defaultJointDecision y defaultCoalitionMove proporcionan
elecciones válidas mediante el movimiento local 1.

La dualidad trata un contramovimiento que responde a cada movimiento de A.
No identifica esa respuesta con una estrategia ordinaria independiente de
la coalición complementaria. La demostración usa lógica clásica y elección;
estos lemas no necesitan las hipótesis de finitud del ámbito de la tesis.

## ATL.lean: historias y semántica de un paso

Se conserva el contenido matemático de Path, pathHistory, Strategy, out_paths
y models. Path pasa de def a abbrev para que Lean despliegue su tipo durante
la aplicación de lemas; sigue siendo exactamente Nat → S. Path es una
secuencia de estados; la legalidad de sus transiciones está garantizada
cuando se demuestra out_paths.

history_not_empty deja de ser un axioma. Se demuestran también
pathHistory_length, pathHistory_zero, pathHistory_succ, pathHistory_getLast
y pathHistory_getElem. Estas pruebas enlazan las listas de estados con la
notación matemática λ[0] ... λ[n], incluido el caso inicial singleton.

out_paths_isSuccessor demuestra que cada paso de un resultado de estrategia
es una transición legal del CGS. defaultStrategy proporciona movimientos
legales incluso en historias que no son computaciones.

strategyNext, strategyHistory y strategyPath construyen un resultado
compatible mediante elección de sucesores legales y recursión sobre Nat.
strategyPath_history identifica sus prefijos; strategyPath_is_outcome
demuestra compatibilidad. out_paths_nonempty establece que toda estrategia
tiene un resultado desde cualquier estado. No requiere finitud de S ni usa
los axiomas de despliegue temporal.

enforce_implies_cannot_avoid deja de ser un axioma: la prueba combina los
movimientos de las dos coaliciones y obtiene un sucesor común.
models_dual_ax_iff_counterMove conecta el dual de next con los
contramovimientos mediante la dualidad de CGS. No afirma equivalencia entre
la capacidad de A y el dual de la capacidad del complemento.

Los ejemplos con #check siguen siendo comprobaciones de tipos, no pruebas
de satisfacción. Se ha corregido el comentario para hacerlo explícito.

## ATL.lean: continuación y equivalencia de next (10 de septiembre)

Este bloque formaliza el párrafo posterior a la definición de resultados
de estrategia en MAIN_REVISADO.tex: cada sucesor permitido se extiende a un
resultado infinito, y cada movimiento inicial se extiende a una estrategia.

- strategyAfter conserva la memoria de un estado anterior: sobre h aplica F
  a s :: h, transportando el movimiento al mismo estado final.
- prependPath y tailPath añaden o retiran el primer estado.
- pathHistory_prepend enlaza esas operaciones con las listas de historias.
- strategyAllows y strategyAllows_congr permiten transportar la condición
  de un paso entre historias iguales, respetando sus tipos dependientes.
- out_paths_prepend_iff caracteriza exactamente un camino compatible por
  su primer paso y un resultado de la estrategia de continuación.
- out_paths_first y out_paths_tail extraen esas dos partes.
- out_paths_extend_first demuestra que CUALQUIER primer sucesor permitido
  por F admite una extensión infinita compatible con la MISMA F.
- strategyWithInitialMove extiende un movimiento inicial a una estrategia
  total, usando movimientos legales por defecto en las otras historias.
- models_ax_iff_strategy demuestra la equivalencia entre la cláusula actual
  de models para next (movimientos) y la formulación mediante una estrategia
  cuyos caminos satisfacen el operando en el instante 1.

Se conservan las definiciones de out_paths y models y sus enunciados previos.
No se supone finitud de S ni se restringen las estrategias a memoryless.
Esta equivalencia de next no demuestra aún los despliegues temporales.

## Automata.lean: revisión de fundamentos

Por indicación del autor se pasa a Automata.lean, dejando abiertas las
obligaciones temporales de ATL.lean.

Correcciones semánticas:
- ABWRun ya no es una etiqueta sobre TODO List Nat. RunTree tiene un dominio
  no vacío, cerrado por padres y hermanos anteriores, y permite hojas.
  Las etiquetas fuera del dominio son irrelevantes.
- RunBranch exige raíz, pertenencia al dominio y conexión padre-hijo.
  Aumentar solamente la longitud no definía una rama.
- validABWRun evalúa los estados de los hijos existentes. ABWLanguage
  cuantifica únicamente sobre ramas infinitas reales. Las hojas legales
  no añaden una condición Büchi.
- buchiCondition exige visitas a F arbitrariamente tarde, también para
  vértices infinitos. cobuchiCondition exige permanecer eventualmente en
  el conjunto bueno. Inf se conserva como recurrencia de un estado concreto.
- recurrentStateBuchi conserva la antigua expresión. Se demuestra que
  implica Büchi en general y es equivalente cuando Q tiene Fintype.
  También se demuestra la equivalencia finita para co-Büchi.
- validABTRun y ABTLanguage completan el esbozo de autómatas de árboles.
  Los índices naturales de hijos de la ejecución son independientes de
  las direcciones Fin k de la entrada. Se admiten varias obligaciones
  en una misma dirección.
- ModelChecks se limita ahora a caminos legales del CGS. Es comprobación
  universal de trazas por un ABW, no model checking estratégico de ATL.
  Satisfiable expresa no vacuidad del lenguaje de palabras.

PosBool, evalPosBool y el dual estructural se conservan. Se prueban
monotonía, involución del dual y su ley semántica. mapPosBool y
dualWithAtoms añaden el dual con renombrado de átomos; su ley de negación
exige una valoración complementaria de los nombres duales. No se cambia
automáticamente el uso del dual en las traducciones posteriores.

ABW.IsFinite y ABT.InThesisScope expresan el ámbito finito de la tesis
(y k > 0 para ABT). Los registros de transición siguen siendo generales:
no se ha demostrado que las construcciones antiguas satisfagan ese ámbito.
En particular LTLForm P y ATLForm P Agt completos no son el conjunto finito
de subfórmulas de una fórmula concreta.

Casos matemáticos de comprobación:
- Una transición inicial top acepta mediante una ejecución de solo raíz,
  independientemente de F.
- Una transición inicial bot rechaza.
- La secuencia 0,1,2,... con todos los estados aceptantes es Büchi, aunque
  no tiene ningún estado recurrente.

Centraltheorem2 recibe únicamente las adaptaciones necesarias a la
recurrencia Büchi: los argumentos por un sumidero recurrente usan
buchi_of_recurrent_state y los argumentos de sufijos transportan los
instantes aceptantes. Esto no certifica sus restantes argumentos.

### Discrepancias posteriores localizadas, todavía sin corregir

- LTLtoAutomata usa dualPosBool para negación sin renombrar estados:
  ltl_delta (neg (next f)) conserva el átomo f. Debe revisarse junto con
  la normalización, la clausura y la condición de aceptación antes de
  afirmar un teorema de traducción.
- Games.emerson_jutla_memoryless_determinacy: resuelto en la revisión Games
  descrita abajo. Se elimina el axioma falso y se demuestra un contraejemplo;
  la determinación correcta queda como obligación explícita sin asumir.
- Centraltheorem2.or_subgame_no_or está declarado para CUALQUIER rho,
  sin hipótesis de ejecución o estrategia. Es falso como está escrito:
  la secuencia constante en statePos (or f g) s lo contradice.
  Requiere revisión de su enunciado y del argumento que pretendía justificar.

Estos axiomas no sustentan las pruebas nuevas de Automata.lean.
La compilación de los módulos posteriores no es una certificación de su
corrección matemática.

## Games.lean: partidas, estrategias y eliminación del axioma falso

Se revisa Games antes de ACG por ser su dependencia semántica directa.
La definición de Arena se conserva y Arena.IsFinite distingue las arenas
finitas de los algoritmos de la tesis de las posibles arenas infinitas ACG.
El conjunto vacío de vértices sigue permitido.

SubArena conserva su condición de totalidad interna. inducedArena construye
la arena sobre el subtipo de vértices conservados, con las aristas originales
restringidas. No se identifica totalidad interna con una propiedad de trampa.

Se conservan las condiciones posicionales de Accept usadas por ACG.
Se añaden playConsistentRej, WinningStrategyRej y WinningRegionRej, exigiendo
partidas legales y compatibles con la estrategia de Reject.

HistoryStrategy se interpreta como (historia anterior, vértice actual).
validHistoryStrategy e historyPlayConsistent precisan legalidad y consulta
de esa historia. Se añaden las condiciones históricas de victoria de ambos
jugadores y se prueban las inclusiones posicional -> histórico.
No se afirma la implicación inversa para un Game arbitrario.

pairedPlay construye por recursión una partida que utiliza la estrategia de
quien posee cada vértice. Se demuestran compatibilidad con ambas estrategias,
existencia de partidas para cada estrategia posicional legal y disjunción
de WinningRegionAcc y WinningRegionRej, para cualquier objetivo complementario,
sin hipótesis de determinación ni finitud.

El antiguo emerson_jutla_memoryless_determinacy se ELIMINA. No tenía usos
en los módulos dependientes revisados. Su enunciado era falso:
GamesRegression.old_determinacy_statement_false lo refuta en una arena
finita de dos vértices, cada uno con un único bucle propio. Reject gana
desde false con objetivo Büchi {true}, pero la secuencia ilegal que salta
de false a true satisface Büchi. Cuantificar sobre esa secuencia hacía
fallar la antigua alternativa de Reject.

BuchiPositionalDeterminacy enuncia ahora, como una proposición definida,
la existencia de estrategias posicionales uniformes que cubren todos los
vértices. NO es un axioma y NO se ha demostrado su validez general.
positional_coverage_of_determinacy solo obtiene la cobertura BAJO la
hipótesis explícita de esa proposición.

Pendientes de este bloque:
- Probar determinación uniforme para las arenas finitas del LaTeX.
- Justificar, si se necesita para ACG infinito, la versión correspondiente.
- Completar los argumentos generales con estrategias históricas, incluida
  su existencia de resultados y la equivalencia con victoria posicional
  bajo las hipótesis adecuadas.
- La aceptación ACG definida mediante WinningRegionAcc sigue siendo una
  aceptación posicional; su correspondencia con runs e historia no se
  obtiene simplemente por compilar.

## ACG.lean: ejecuciones y semántica estratégica local

Se contrasta este bloque con MAIN_REVISADO.tex v0.19: cobertura por átomos,
ejecuciones y juego de aceptación. Se conservan StrategicAtom, ACG y el
grafo acgE anterior; no se modifica todavía la traducción de ATL.

ACG.InThesisScope expresa finitud del alfabeto, agentes y Q, y no vacuidad
de agentes. No exige finitud de los estados del CGS. Es una condición
explícita, todavía pendiente de verificar para la traducción concreta.

acgAtomCoverage formaliza las etiquetas de hijos requeridas:
- silent conserva el estado del CGS.
- box exige existe movimiento de A, para toda respuesta del complemento.
- diamond exige para todo movimiento del complemento, existe respuesta de A.

Cada átomo tiene sus propios testigos. acg_box_coverage_iff conecta box con
moveOutcome. acg_diamond_coverage_iff_counterMove conecta diamond con un
contramovimiento CONTRA el complemento; no es una estrategia ordinaria
independiente de ese complemento. acg_diamond_quantifier_duality demuestra
la negación del orden de cuantificadores correspondiente.

ACGRun reutiliza RunTree, con dominio explícito y etiquetas Q × S.
validACGRunFrom comprueba raíz, modelo positivo H y cobertura de cada átomo
seleccionado en cada nodo real. Se admiten hijos adicionales y repetidos.
acceptingACGRun exige Büchi sobre todas las ramas infinitas reales,
incluidos los estados alcanzados mediante pasos silenciosos.
AcceptsCGSByRunFrom y AcceptsCGSByRun expresan esta aceptación.
Se demuestra aceptación de una transición top mediante una ejecución de
solo raíz y rechazo de una transición bot.

AcceptsCGS conserva su significado anterior: victoria POSICIONAL en el
juego. AcceptsCGSByHistoryFrom introduce la versión con historia completa.
acg_positional_implies_history demuestra solamente la inclusión inmediata.
NO se identifica ninguna de estas nociones con aceptación por ejecuciones
sin demostrar la equivalencia correspondiente.

acg_box_response_iff y acg_diamond_response_iff identifican exactamente
las respuestas legales del juego con resultados de movimientos.
acg_silent_step_iff comprueba el paso silencioso.
acgE_top_iff y acgE_bot_iff comprueban que los sumideros son absorbentes.

Discrepancias y obligaciones globales:
- acgE contiene opciones adicionales de rendición hacia el sumidero perdedor
  de quien elige. Esto totaliza la arena; queda justificar formalmente su
  correspondencia con el juego de la tesis y la semántica por ejecuciones.
- El juego reutiliza posiciones intermedias que omiten información de
  procedencia (por ejemplo q en modelPos). Su correspondencia debe tratarse
  en la prueba global, sin presumir que es un error o una equivalencia.
- Falta demostrar ejecuciones aceptantes <-> victoria con historia,
  incluyendo la construcción del árbol y la correspondencia Büchi.
- La reducción de victoria histórica a posicional no está demostrada aquí.
- Faltan la clausura finita específica de la fórmula y las hipótesis
  necesarias para las construcciones y los algoritmos finitos.

## ATLCompilation.lean: contrato central y normalización

Este módulo nuevo importa ACG, pero no Centraltheorem2. Se incluye como
objetivo propio de lake build. El material anterior permanece disponible
para rescatar pruebas; no es la base de confianza de los resultados nuevos.

Referencia: MAIN_REVISADO.tex v0.19, definición ATL Normal Form, clausura
histórica y sección ATL to Automata over Concurrent Game Structures.

Form representa explícitamente constantes, literales, conjunción,
disyunción y modalidades next/globally/until. Un booleano en literales
y modalidades indica negación exterior (true = negada); en truth el
booleano es el valor de la constante. Los operandos son siempre Form.
No existe un constructor de negación booleana arbitraria.

Holds reproduce las cláusulas ATL: next mediante movimientos; G y U
mediante estrategias sobre historias y sus resultados. normalize recorre
la sintaxis ATLForm con una polaridad; empuja las negaciones booleanas y
normaliza recursivamente los operandos estratégicos sin intercambiar
coaliciones. normalize_correct prueba, para todo CGS y estado, que la
polaridad positiva conserva models y la negativa representa su negación.
No depende de los axiomas de despliegue temporal.

negate representa la negación normalizada de Form. Se demuestran su
corrección semántica y su involución. La regresión normalize_neg_or_bot
comprueba que neg(bot or bot) se traduce a conj(truth true, truth true).

nodeCount e inputSize cuentan nodos sintácticos, no bytes de coaliciones o
proposiciones. normalize_size_le prueba que esta forma normal no aumenta
ese número de nodos. La conjunción es primitiva en Form; al expandir
abreviaturas en ATLForm el tamaño de entrada ya incluye dicha expansión.

closureCandidates enumera cada subfórmula, su negación normalizada y,
para cada G/U, los dos estados next sobre la modalidad temporal POSITIVA.
Retiene duplicados. CandidateIndex usa Fin de la longitud de la lista;
candidateLabel interpreta cada índice.
Se prueban pertenencia de la raíz y longitud <= 4 * nodeCount, y se obtiene
longitud <= 4 * inputSize para la entrada normalizada.
ESTO TODAVÍA ES UNA LISTA CANDIDATA: falta probar las propiedades de
clausura, su relación exacta con cl(phi) y la pertenencia de todos los
destinos de deltaSpec. No se afirma que sea ya la clausura certificada.

deltaSpec y buchiSpec expresan las tablas de la tesis sobre Form:
conjunción/disyunción delegan en átomos silenciosos; next negado responde
contra la coalición original mediante diamond con complemento; G y U
conservan sus obligaciones y sus duales correspondientes.
deltaSpec no usa la regla defectuosa de dualPosBool del archivo antiguo.
Estas son definiciones: todavía falta restringirlas a índices finitos y
demostrar su corrección global.

Output empaqueta un número finito de estados y un ACG sobre Fin.
Correct enuncia equivalencia de aceptación POR EJECUCIONES y satisfacción
ATL para todo estado de cada CGS dentro del ámbito explícito, sin exigir
finitud de S. Mantiene el vocabulario P completo en las etiquetas; habrá
que justificar su correspondencia con la proyección a AP(phi) del LaTeX.
LinearStates enuncia una cota uniforme de estados para un compilador.
Ni existencia del compilador ni Correct ni LinearStates se asumen.

Orden de obligaciones restantes:
1. Certificar closureCandidates (clausura, duales, continuaciones y destinos).
2. Construir el ACG sobre índices y enlazar sus etiquetas con deltaSpec/B.
3. Probar aceptación <-> Holds por casos; cerrar los lemas temporales y
   argumentos de progreso que esos casos necesiten.
4. Componer con normalize_correct para obtener Correct sobre la entrada.
5. Probar la equivalencia ejecución/juego como teorema separado.
6. Implementar una representación compartida indexada, definir su coste y
   demostrar O(inputSize), distinguiéndolo de la cota de estados.

La enumeración mediante árboles/listas es una especificación matemática:
su cota de longitud NO prueba tiempo lineal. negate puede recorrer árboles
y las concatenaciones pueden repetir trabajo. El compilador eficiente
requerirá referencias compartidas, recorridos controlados y una prueba
de correspondencia con esta especificación.

## ATLCompilation.lean: cierre de transiciones y ACG indexado

candidates_negate_iff identifica la lista asociada a una fórmula y a su
negación normalizada por pertenencia (no por orden ni multiplicidades).
candidates_trans demuestra que, si q pertenece a la lista de f, todos los
candidatos de q pertenecen también a la lista de f. Cubre los estados next
auxiliares sobre las modalidades temporales positivas y ambas polaridades.

AllTargets recorre TODOS los átomos de una transición, tanto en conjunciones
como en disyunciones. delta_targets_local comprueba las reglas de deltaSpec
y delta_targets_closed transporta ese cierre a cualquier estado de la lista.
Esta propiedad es sintáctica: no depende de escoger una rama aceptante.

memberIndex obtiene una ocurrencia de cada fórmula incluida en la lista.
stateIndex lo extiende a una función total para mapPosBool, con un índice
de raíz por defecto fuera de la lista. delta_targets_closed demuestra que
ningún átomo real de las transiciones utiliza ese caso por defecto.
stateIndex_label prueba que recuperar la etiqueta de un índice elegido
devuelve la fórmula original.

finiteAutomaton construye un ACG cuyo tipo de estados es CandidateIndex f,
es decir Fin de la longitud de la lista. finite_initial_label identifica la
raíz; finite_delta_labels demuestra igualdad exacta con deltaSpec después
de recuperar las etiquetas, incluidos átomos, coaliciones y estructura
booleana; finite_buchi_label conserva la condición de aceptación.

compile normaliza la entrada y empaqueta este ACG finito.
compile_linear_states demuestra LinearStates compile con constante 4.
Es una construcción matemática no computable mediante elección clásica:
NO constituye todavía el algoritmo ejecutable de tiempo lineal.

Las entradas duplicadas permanecen como índices distintos. La igualdad de
transiciones recuperadas no es por sí sola un teorema de equivalencia de
lenguajes: la prueba de soundness/completeness deberá tratar explícitamente
la interpretación de esos índices. Tampoco se afirma aún minimalidad de
la lista respecto de la definición histórica de cl(phi).

Pendientes tras este bloque:
- Caracterización exacta/minimalidad de la clausura histórica, si se exige
  literalmente Q = cl(phi), y tratamiento de índices duplicados.
- Correct compile: aceptación por ejecuciones <-> semántica ATL.
- Proyección del vocabulario a AP(phi) y ámbito finito del alfabeto.
- Equivalencia con el juego y obligaciones temporales auxiliares.
- Representación compartida ejecutable, modelo de coste y prueba temporal.

## ATLCompilation.lean: aceptación de casos base y corrección local de next

covered_model_iff demuestra que existe un modelo positivo H cuyos átomos
están cubiertos si y solo si la transición es verdadera bajo la valoración
de cobertura. Usa la monotonía ya probada de evalPosBool; no supone una
estrategia ni una ejecución aceptante.

LocalStep interpreta los destinos mediante Holds. Se prueban local_truth,
local_lit, local_conj, local_disj y local_next para ambas polaridades.
El caso positivo de next utiliza acg_box_coverage_iff. El negativo utiliza
acg_diamond_coverage_iff_counterMove, la involución del complemento,
negate_correct y goranko_van_drimmelen, todos demostrados anteriormente.
No depende de los axiomas de despliegue temporal G/U.

coverage_map y eval_coverage_map demuestran que recuperar las etiquetas
conserva la cobertura estratégica. finite_local_step enlaza LocalStep
con la existencia del modelo cubierto en la transición del ACG indexado.
La valoración de hijos aquí es semántica (Holds), no la existencia de
subejecuciones aceptantes: la composición/extracción de árboles sigue
siendo una obligación independiente.

finite_truth_acceptance y finite_lit_acceptance demuestran la equivalencia
COMPLETA entre aceptación por ejecuciones y verdad para cada estado base,
en cualquier índice de cualquier finiteAutomaton root, no solo en la raíz.
Las pruebas usan ejecuciones de una sola raíz cuando delta = top y
imposibilidad de ejecución válida cuando delta = bot.

finite_base_acceptance agrupa esos casos. compile_correct_of_base compone
el resultado con normalize_correct y obtiene Correct f (compile f) siempre
que normalize f false sea una constante o un literal.
Se derivan compile_top_correct, compile_bot_correct, compile_prop_correct
y compile_neg_prop_correct. Son teoremas de corrección para esas entradas,
incluidos ambos sentidos de la equivalencia y todo CGS/estado del contrato.
El caso bot prueba rechazo real, no una conclusión desde una hipótesis
imposible de satisfacción.

Pendientes:
- Componer y extraer ejecuciones aceptantes para convertir las condiciones
  locales de conjunción, disyunción y next en equivalencias globales.
- Probar G/U y sus duales con sus argumentos de invariancia y progreso.
- Correct compile para entradas arbitrarias, ejecución/juego y tiempo lineal.
- Se mantienen las obligaciones de correspondencia exacta de clausura,
  índices duplicados y vocabulario registradas en la etapa anterior.

## ACG.lean: extracción, unión finita y aceptación booleana

Se añade el espacio de nombres ACGRunOps. Los registros ACG, RunTree y la
semántica existente se conservan. No se modifica la condición Büchi.

child restringe un árbol al subárbol de un hijo real. liftBranch antepone
la raíz y el índice de ese hijo. branch_tail demuestra que toda rama
infinita elige un primer hijo y permanece bajo él. buchi_child conserva la
aceptación al extraer ese subárbol, usando recurrencia arbitrariamente tarde.

graft añade una raíz a una familia Fin n de árboles. Admite n=0. Se verifican
dominio, cierre por padres y hermanos anteriores, etiquetas y ramas.
buchi_graft prueba que, si todos los árboles unidos son aceptantes, también
lo es el árbol unido: cada rama infinita es un prefijo de un paso seguido
de una rama de uno de los árboles. No supone finitud de los estados del CGS.

valid_child y accepting_child preservan validez ACG y aceptación.
child_accepts obtiene aceptación desde la configuración de cada hijo real.
coverage_mono transporta cobertura bajo inclusión de etiquetas.
acceptance_root_condition obtiene, de una ejecución aceptante, la transición
raíz satisfecha bajo la valoración «esta configuración tiene ejecución
aceptante». Es una condición necesaria para cualquier transición ACG.

valid_graft y accepts_graft ensamblan una familia finita de ejecuciones.
Solo se exige una nueva obligación de cobertura en la raíz; los demás
nodos heredan sus obligaciones de la ejecución correspondiente.
accepts_finite_family permite dar configuraciones aceptadas sin exponer
sus árboles testigo; los selecciona mediante elección clásica.

accepts_silent_iff, accepts_and_iff y accepts_or_iff son equivalencias
COMPLETAS de aceptación por ejecuciones para transiciones silenciosas,
conjunciones y disyunciones de dos átomos silenciosos. Son resultados
genéricos para cualquier ACG y CGS; no dependen de determinación,
estrategias posicionales ni los axiomas temporales pendientes.
No necesitan el axioma falso or_subgame_no_or de Centraltheorem2.

Pendientes:
- Aplicar estas equivalencias al ACG indexado y organizar la inducción
  de corrección sobre Form.
- Para box/diamond, seleccionar y enumerar una familia finita de
  configuraciones que cubra los movimientos; relacionar con next.
- Probar G/U y sus duales, donde la composición local no reemplaza los
  argumentos globales de invariancia y progreso.
- Permanecen ejecución/juego, clausura histórica exacta, vocabulario,
  índices duplicados y complejidad temporal en sus alcances registrados.

## CGS/ACG/ATLCompilation: finitud local y aceptación global de next

CGS.lean incorpora finite_local_moves, mediante una inyección de cada
movimiento legal en Fin(num_moves a s + 1), y finite_coalition_moves bajo
Finite Agt. Esta última prueba combina cada movimiento parcial con uno
complementario por defecto y usa la recuperación por restricción.
No se exige finitud de S ni cota uniforme de movimientos entre estados.
Se añade la importación específica Mathlib.Data.Finite.Prod.

ACGRunOps.accepts_box_iff y accepts_diamond_iff son equivalencias completas
de aceptación por ejecuciones para una transición que consta de un solo
átomo estratégico. La necesidad se obtiene por extracción de subejecuciones.
Para la suficiencia se enumeran los movimientos complementarios mediante
una equivalencia con Fin n y se usa accepts_finite_family.
En box se conserva un único movimiento propio; en diamond se elige una
respuesta propia para cada movimiento recibido. No se intercambian los
cuantificadores ni se identifican contramovimientos con estrategias
ordinarias independientes.

En ATLCompilation se demuestran finite_conj_acceptance y
finite_disj_acceptance para el autómata indexado, con aceptación real
de sus índices de destino. finite_next_root_iff enlaza la aceptación
completa del estado next (ambas polaridades) con la cobertura de sus
destinos aceptados en la transición indexada.

coverage_congr_target y eval_coverage_congr_targets transportan
equivalencias sobre las configuraciones de destino. finite_next_correct_step
demuestra el PASO DE INDUCCIÓN de next: bajo corrección de todos sus
destinos reales (AllTargets), aceptación equivale a Holds de next.
La hipótesis de inducción está explícita; no se asume Correct compile.

finite_next_base_correct descarga esa hipótesis cuando el operando de
next es una constante o un literal. compile_correct_of_next_base compone
con la normalización y usa la finitud de agentes del contrato.
compile_ax_prop_correct y compile_neg_ax_prop_correct son instancias
incondicionales de Correct para <<A>> X p y su negación.
El resultado general también cubre next sobre literales negados y constantes
cuando se aportan las correspondientes igualdades de normalización.

Pendientes:
- Organizar la inducción completa sobre fórmulas y sus negaciones,
  utilizando los casos base, las reglas booleanas y el paso de next.
- Desarrollar G/U y sus duales con las condiciones globales de progreso.
- Las obligaciones de vocabulario, representación exacta de la clausura,
  ejecución/juego y complejidad temporal se mantienen.
- La enumeración mediante elección y equivalencias finitas es una prueba
  de existencia; no certifica un algoritmo ejecutable de tiempo lineal.

## Próximas obligaciones

La continuación tras un primer estado, la extensión de sucesores y el
puente de next quedan demostrados en este bloque. Falta construir y
verificar la composición de estrategias elegidas para los distintos
sucesores; después se abordarán los despliegues de G y U.

Persisten como axiomas ag_unfold, au_unfold, neg_ag_unfold y neg_au_unfold.
También queda revisar normalización, clausura y los módulos posteriores.
La compilación conjunta no convierte estas suposiciones en teoremas.

## Validación

Comprobación completa correcta en GitHub Actions:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34394313999

Commit comprobado: 056bc436942148d2f4b761ae6bc0a0581dcd04ca.
El código CGS fue introducido en b709dfcbafa916f9b5ad83c6c7915a7d8291c449.
lake build finalizó correctamente (146 trabajos), con todos los objetivos
del lakefile, incluido Centraltheorem2. Persisten advertencias de estilo.

Consultas #print axioms comprobadas en el registro:

- goranko_van_drimmelen: propext, choice, Quot.sound.
- moveOutcome_iff_complement: propext, choice, Quot.sound.
- fullCoalition_outcome_iff: Quot.sound.

Estas tres consultas no contienen sorryAx ni axiomas propios del proyecto.
CGS.lean ya no contiene pruebas sorry. Esto no certifica los axiomas o
enunciados del resto del repositorio.

La generación de documentación queda reservada a main en el workflow; las
ramas de revisión conservan la compilación y las comprobaciones de Lean.

### Validación del bloque ATL

GitHub Actions finalizó correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34397473684

Commit de código comprobado: 04579052e911b7a8a65c3292279f5bde86ee845a.
lake build finalizó correctamente (146 trabajos), incluido el recompilado
de ATL y de los módulos dependientes. Persisten advertencias de estilo.

Dependencias observadas con #print axioms:

- history_not_empty: propext.
- pathHistory_getLast: propext, Quot.sound.
- out_paths_isSuccessor: propext, Quot.sound.
- out_paths_nonempty: propext, choice, Quot.sound.
- enforce_implies_cannot_avoid: propext, choice, Quot.sound.
- models_dual_ax_iff_counterMove: propext, choice, Quot.sound.

Ninguna de estas seis consultas contiene sorryAx ni axiomas propios del
proyecto. En particular, no dependen de los despliegues temporales pendientes.
Los errores intermedios de simplificación y transporte dependiente quedaron
resueltos en el commit comprobado; no se debilitaron los enunciados.

### Validación de continuación y next (10 de septiembre)

Comprobación completa satisfactoria:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34448564417

Commit comprobado: 79e736a4cca80f45302d3179b80d585b60b19795.
lake build terminó correctamente (146 trabajos), recompilando ATL y sus
dependientes, incluido Centraltheorem2. Persisten advertencias de estilo.

Consultas #print axioms:

- out_paths_prepend_iff: propext.
- out_paths_tail: propext, Quot.sound.
- out_paths_extend_first: propext, choice, Quot.sound.
- models_ax_iff_strategy: propext, choice, Quot.sound.

Ninguna de estas consultas contiene sorryAx ni axiomas propios del proyecto.
Las operaciones de continuación y la equivalencia de next no dependen de
ag_unfold, au_unfold ni sus versiones negadas. Los cuatro despliegues
temporales siguen pendientes como axiomas; este bloque no los certifica.

### Validación de Automata.lean

Comprobación completa satisfactoria:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34450565689

Commit comprobado: 60a99a236bc5499e89cc618802854a4ad0cb817d.
Las modificaciones conjuntas de Automata y Centraltheorem2 se introdujeron
en c73f4e68df9c2eda8272fc941f003c41e560c119. Los errores intermedios de
escritura y simplificación fueron corregidos sin cambiar los enunciados.
lake build terminó correctamente (678 trabajos), incluidos todos los
módulos configurados. Persisten advertencias de estilo y recomendaciones
de usar Finite en lugar de Fintype en los enunciados de equivalencia finita.

Dependencias verificadas:
- evalPosBool_dual y evalPosBool_dualWithAtoms:
  propext, choice, Quot.sound.
- buchi_iff_recurrentState_of_fintype y cobuchi_iff_Inf_of_fintype:
  propext, choice, Quot.sound.
- ABW_accepts_if_initial_top: propext.
- ABW_rejects_if_initial_bot: ninguna.
- out_paths_legal: propext, Quot.sound.
- evalPosBool_mono: ninguna.
- no_recurrent_state_in_nat_sequence: propext, Quot.sound.

Las nueve consultas no contienen sorryAx ni axiomas propios del proyecto.
Las nuevas definiciones y los lemas indicados han sido comprobados; no se
ha demostrado aquí un teorema de traducción LTL/ATL a autómatas, un teorema
de complementación de lenguajes, ni la finitud de las construcciones antiguas.

### Validación de Games.lean

Comprobación completa satisfactoria:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34452609771

Commit comprobado: 4883edf6b87fa3947b8096e7d661dff65596959a.
lake build terminó correctamente (678 trabajos), incluidos Games, ACG
y Centraltheorem2. La eliminación del axioma antiguo no requirió cambios
en los consumidores. Persisten advertencias de estilo.

Consultas de dependencias:
- pairedPlay_consistent, consistent_play_exists_acc,
  consistent_play_exists_rej y winningRegions_disjoint:
  propext, choice, Quot.sound.
- positional_win_is_history_win_acc y positional_win_is_history_win_rej:
  ninguna.
- GamesRegression.old_determinacy_statement_false:
  propext, choice, Quot.sound.

Las siete consultas no contienen sorryAx ni axiomas propios del proyecto.
Games.lean no declara axiomas ni contiene pruebas sorry.
BuchiPositionalDeterminacy es solamente el enunciado de una obligación:
esta compilación NO demuestra determinación uniforme de Büchi.

### Validación de ACG.lean

Comprobación completa satisfactoria:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34454657924

Commit comprobado: eea9d5da6027b6def599a45f2943588cdde7ca83.
Las adiciones se introdujeron en 2d67b01256eb74a5774e286850efd994b52f5e68.
Se corrigió un paso de transporte dependiente del complemento sin cambiar
el enunciado. lake build terminó correctamente (678 trabajos), incluidos
ACG y los módulos dependientes. Persisten advertencias de estilo.

Las ocho consultas #print axioms de este bloque:
acg_box_coverage_iff, acg_diamond_coverage_iff_counterMove,
acg_diamond_quantifier_duality, acg_accepts_top_by_run,
acg_rejects_bot_by_run, acg_positional_implies_history,
acg_box_response_iff y acg_diamond_response_iff
dependen únicamente de propext, choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.

ACG.lean no introduce axiomas ni pruebas sorry. La compilación verifica
los resultados locales indicados; no demuestra todavía la equivalencia
entre ejecuciones y juego ni el teorema principal ATL -> ACG.

### Validación de ATLCompilation.lean

GitHub Actions completado correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34458162767

Commit comprobado: 68c361b3df7d50d284ed11b71a4ea45cb084980b.
El nuevo módulo y su objetivo de compilación se introdujeron en
be88cff02d279b0e52222e92a80336063f39eab3.
lake build finalizó correctamente (680 trabajos), incluidos los módulos
anteriores y ATLCompilation. La mayor parte de la demora del trabajo estuvo
en restaurar/guardar cachés, no en comprobar los nuevos teoremas.

Consultas #print axioms:
- normalize_correct y negate_correct: propext, Classical.choice, Quot.sound.
- negate_involutive: propext.
- normalize_size_le e input_candidates_bound: propext, Quot.sound.

Ninguna contiene sorryAx ni axiomas propios del proyecto.
El módulo no declara axiomas ni contiene pruebas sorry.
La primera compilación detectó sintaxis de un identificador reservado y
del ámbito Classical, y un paso de De Morgan que se completó explícitamente.
Se corrigieron sin debilitar los enunciados.
Persisten advertencias de estilo. La normalización y las cotas indicadas
están demostradas; la clausura completa, el compilador finito, soundness,
completeness y el coste de ejecución siguen pendientes.

### Validación del cierre y compilador finito

GitHub Actions completado correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34459578089

Commit comprobado: f3fbdf1edf77130ceca1b8b020b784e3ab597427.
El bloque se introdujo en fef3f3236bc645902e19d16e126eaa683ce4a43f.
lake build finalizó correctamente (680 trabajos).
La primera compilación detectó el nombre de un lema de listas y transportes
entre pertenencia y su expansión booleana; se corrigieron sin cambiar los
enunciados. Persisten advertencias de estilo.

Consultas #print axioms:
- candidates_trans: propext.
- delta_targets_closed, finite_initial_label, finite_delta_labels y
  compile_linear_states: propext, Classical.choice, Quot.sound.

Ninguna de las cinco consultas nuevas contiene sorryAx ni axiomas propios
del proyecto. Las cinco consultas de la etapa de normalización también
mantienen sus dependencias verificadas.
La salida finita y su cota de estados están construidas y demostradas.
No se ha demostrado Correct compile ni la cota de tiempo de construcción.

### Validación de casos base y condiciones locales

GitHub Actions completado correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34461143370

Commit comprobado: 6477271f9ca6f79b8cfa42cf06ee46c25291e11b.
El bloque se introdujo en c94641d69262fc14ff4ff5ffa257dd6731c90b78.
lake build finalizó correctamente (680 trabajos).
Se corrigió un paso de inferencia de tipo en la inversión de una
equivalencia para next negado, sin alterar el enunciado.

Consultas #print axioms:
- covered_model_iff: ninguna.
- local_next_positive, local_next_negative, finite_local_step,
  finite_base_acceptance, compile_correct_of_base, compile_top_correct,
  compile_bot_correct, compile_prop_correct y compile_neg_prop_correct:
  propext, Classical.choice, Quot.sound.

Las diez consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.
Los cuatro casos base del contrato Correct están demostrados. La corrección
local de next no se presenta como aceptación global del caso next; faltan
las operaciones sobre ejecuciones y su preservación de la aceptación.

### Validación de operaciones sobre ejecuciones y aceptación booleana

GitHub Actions completado correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34462671564

Commit comprobado: a23a293cf173bb527b037d1b4581717924e26145.
Las operaciones se introdujeron en 69af4f3cbcce52156f75ceae2129868391f0dbfc.
lake build finalizó correctamente (680 trabajos), incluidos ACG,
ATLCompilation y Centraltheorem2.
La primera compilación detectó una simplificación recursiva y dos
expresiones pendientes de desplegar; se corrigieron sin modificar los
enunciados ni aumentar los límites de recursión.

Consultas #print axioms:
- buchi_graft: propext, Quot.sound.
- buchi_child, child_accepts, acceptance_root_condition, accepts_graft,
  accepts_silent_iff, accepts_and_iff y accepts_or_iff:
  propext, choice, Quot.sound.

Las ocho consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.
Estas equivalencias de aceptación son genéricas para ACG. Falta aplicarlas
a la inducción del compilador y completar las reglas estratégicas y
temporales. La compilación no certifica el axioma falso aún presente en
Centraltheorem2; las pruebas nuevas no dependen de ese módulo.

### Validación de finitud local y aceptación global de next

GitHub Actions completado correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34464260059

Commit comprobado: 8c34ea9b466a4a028dfc582e54431fe4bf078a49.
Los cambios coordinados de CGS, ACG y ATLCompilation se introdujeron en
07ab3fc7fd9398749f24840caa239fe0bef4062f.
lake build finalizó correctamente (746 trabajos), con todos los objetivos.
La primera compilación detectó la ausencia de la instancia Pi.finite;
se localizó en la fuente de Mathlib v4.33.1 y se importó
Mathlib.Data.Finite.Prod. No se añadieron hipótesis matemáticas.
Persisten advertencias de estilo.

Consultas #print axioms:
- finite_local_moves, finite_coalition_moves, accepts_box_iff,
  accepts_diamond_iff: propext, choice, Quot.sound.
- finite_conj_acceptance, finite_disj_acceptance, finite_next_root_iff,
  finite_next_correct_step, finite_next_base_correct,
  compile_ax_prop_correct y compile_neg_ax_prop_correct:
  propext, Classical.choice, Quot.sound.

Las once consultas no contienen sorryAx ni axiomas propios del proyecto.
El paso de next general conserva una hipótesis de inducción explícita
sobre los destinos; las instancias sobre proposiciones y sus negaciones
son pruebas completas del contrato Correct para esas entradas.
No se afirma todavía Correct compile para todas las fórmulas ATL.


### Corrección completa del fragmento booleano y next

Se incorpora NextFragment para fórmulas normalizadas sin G/U y NextOnly
para la sintaxis ATL original, con negación arbitraria y next anidado.
No se cambia la construcción del autómata ni la semántica de aceptación.

negate_nodeCount demuestra que la negación normalizada preserva el tamaño;
nextFragment_negate preserva el fragmento. nextFragment_targets_decrease
prueba que cada destino de transición permanece en el fragmento y tiene
tamaño estrictamente menor. Esto incluye el destino negado de diamond.

finite_nextFragment_correct cierra la inducción fuerte sobre el tamaño
de la fórmula que etiqueta el estado. Vale para cualquier índice cuya
etiqueta pertenezca al fragmento, incluso dentro de un autómata de una
fórmula mayor. Las hipótesis de corrección de todos los destinos se
descargan mediante esa inducción: no quedan supuestas.

normalize_nextOnly conecta el fragmento de entrada con el normalizado.
compile_nextOnly_correct demuestra el contrato Correct completo para
toda entrada NextOnly: aceptación por ejecuciones si y solo si satisfacción
ATL, para todo CGS del alcance de la tesis y todo estado inicial.
Se permiten coaliciones distintas y anidamientos arbitrarios de next,
negaciones y conectores booleanos.

Este resultado no incluye G/U, la equivalencia ejecución-juego ni una
cota de tiempo del compilador no computable. La cota lineal de estados
previamente demostrada sigue siendo una obligación distinta del tiempo.

Validación: https://github.com/david-arruga/ATL-LEAN/actions/runs/34465938485
Commit verificado: 768474bc70d2741de7539170597bf22391d63c7d.
Introducido en d4bc409cf2eedb0f3c3e0923c40d8566d40810aa.
lake build terminó correctamente (746 trabajos). Se corrigieron dos
reducciones explícitas de atomTarget y se eliminaron las instrucciones
aritméticas que quedaron redundantes. No se cambiaron los enunciados
ni se añadieron hipótesis. Persisten advertencias de estilo.

Consultas #print axioms:
- negate_nodeCount: propext.
- normalize_nextOnly: ninguna.
- nextFragment_targets_decrease, finite_nextFragment_correct y
  compile_nextOnly_correct: propext, Classical.choice, Quot.sound.

Las cinco consultas no contienen sorryAx ni axiomas propios del proyecto.
Siguiente etapa: G/U, cuyos destinos autorreferentes impiden utilizar
únicamente la disminución estricta del tamaño; requieren los argumentos
temporales y de aceptación de Büchi correspondientes.


### Fundamentos temporales: continuación de estrategias y progreso Büchi

Se añaden pruebas directas en ATLCompilation, sin usar los axiomas
ag_unfold, au_unfold, neg_ag_unfold o neg_au_unfold del módulo histórico ATL.

PathUntil expresa strong until sobre un camino. pathUntil_prepend_iff
descompone su testigo temporal: objetivo en el estado inicial, o condición
izquierda inicial y un testigo en el sufijo. El testigo puede depender del
camino; no se presupone un horizonte común para todos los resultados.

globally_strategy_after y until_strategy_after prueban que la continuación
strategyAfter de LA MISMA estrategia gana en cada primer sucesor permitido.
La continuación recuerda el estado inicial; no presupone estrategias
posicionales. Para until se exige que el objetivo aún sea falso al inicio.

globally_positive_step y until_positive_step deducen las obligaciones
semánticas del primer paso desde Holds. La no vacuidad de out_paths permite
recuperar la condición del estado inicial. globally_positive_to_local y
until_positive_to_local transportan estas obligaciones a deltaSpec.
Son implicaciones necesarias, no equivalencias de despliegue completas
ni pruebas globales de aceptación.

accepting_branch_leaves_rejecting_formula prueba que, después de cualquier
posición de una rama infinita aceptante, aparece una etiqueta de fórmula
distinta de una fórmula no Büchi dada. Se compara la etiqueta decodificada,
no el índice: alternar entre ocurrencias duplicadas no elude el resultado.
accepting_branch_until_progress y accepting_branch_neg_globally_progress
lo especializan a U positivo y G negado. No se exige finitud de S.

Límite esencial: salir de la etiqueta no demuestra por sí solo alcanzar
el objetivo temporal. Falta construir/seleccionar la rama de continuación
pertinente y usar validez y cobertura para relacionar su salida con la
obligación semántica. Tampoco se afirma una cota uniforme de tiempo.

Pendiente: composición de estrategias para los conversos de despliegue;
construcción/extracción de ejecuciones y estrategias temporales; progreso
completo de U/negG y persistencia de G/negU; integración en Correct general.
Los cuatro axiomas históricos permanecen identificados, pero ninguna
prueba nueva de este bloque debe depender de ellos.

Validación satisfactoria a la primera:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34466921854
Commit verificado: 9edba6d7396f18d4651b26ce275e6332ab2a230f.
lake build terminó correctamente (746 trabajos).

Consultas #print axioms:
- pathUntil_prepend_iff: ninguna.
- globally_strategy_after, until_strategy_after: propext.
- globally_positive_step, until_positive_step, globally_positive_to_local,
  until_positive_to_local, accepting_branch_until_progress y
  accepting_branch_neg_globally_progress:
  propext, Classical.choice, Quot.sound.
Las nueve consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Composición de estrategias y corrección local de todas las transiciones

spliceStrategy combina un movimiento inicial mu con una familia K de
estrategias sobre historias. Tras observar el primer sucesor t, utiliza
K t sobre TODO el sufijo. No vuelve a seleccionar K según el estado
actual, evitando reiniciar el progreso temporal en cada paso.
Los movimientos en historias ajenas siguen siendo legales.

out_paths_splice_tail demuestra que cada resultado de la estrategia
compuesta empieza con un sucesor permitido por mu y que todo su sufijo
es un resultado de K t. La estrategia puede seguir dependiendo de la
historia; no se usa determinación posicional ni finitud de S.

globally_positive_of_step y until_positive_of_step prueban los conversos
de las implicaciones de la etapa anterior. Se eligen estrategias ganadoras
para cada sucesor permitido y estrategias por defecto en los demás estados.
En U, si el objetivo vale inicialmente se usa el testigo 0; en otro caso
el testigo del sufijo se incrementa en 1, preservando la condición izquierda.
No se supone un testigo temporal uniforme entre caminos.

globally_positive_unfold y until_positive_unfold son equivalencias
semánticas completas en la sintaxis normalizada, demostradas desde las
definiciones. local_globally_positive/local_until_positive las trasladan
a las transiciones; local_globally_negative/local_until_negative derivan
los casos negados usando negación lógica y local_next_negative, conservando
los cuantificadores estratégicos.

local_step_correct reúne TODOS los constructores de Form, incluidos
G/U positivos y negados, sin hipótesis de pertenencia al fragmento next.
finite_local_step_correct demuestra lo mismo para las transiciones
efectivas sobre índices del autómata finito.

Límite del resultado: la cobertura de destinos se evalúa con Holds.
No se ha sustituido todavía Holds por aceptación de ejecuciones en los
ciclos temporales. Una ecuación local no selecciona por sí sola el punto
fijo correcto; siguen pendientes persistencia/progreso y la correspondencia
global de ejecuciones con estrategias. Correct general NO está demostrado.

Los axiomas históricos de ATL siguen en su módulo por compatibilidad,
pero estas pruebas no los utilizan. Eliminar/reubicar esos enunciados
requiere organizar las dependencias para no crear un ciclo de imports.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34467550536
Commit verificado: 0efce6802e3fb3b1a9c7f0b62b316ff3f662c3e2.
La composición y los casos positivos se introdujeron en
42924db703f0bdd4e6c88327c1955cb9a88ce2e9.
lake build terminó correctamente (746 trabajos), sin correcciones de
prueba necesarias en este bloque. Persisten advertencias de estilo.

Las diez consultas #print axioms de spliceStrategy_initial,
out_paths_splice_tail, globally_positive_unfold, until_positive_unfold,
local_globally_positive, local_until_positive, local_globally_negative,
local_until_negative, local_step_correct y finite_local_step_correct
devuelven únicamente propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.


### Inducción sobre continuaciones no aceptantes

ActualNode restringe el dominio a nodos reales de una ejecución.
RejectingChild orienta la relación de hijo a padre y exige que el hijo
no sea Büchi. No afirma que todas las aristas de la ejecución disminuyan.

buchi_rejecting_root_accessible demuestra Acc de la raíz para esa relación.
Si Acc fallase, inaccessible_has_predecessor permitiría elegir un hijo
inaccesible, repetir la elección y construir una rama real infinita con
todos sus nodos posteriores a la raíz no aceptantes. Aplicar Büchi desde
la posición 1 contradice esa rama. La prueba usa elección clásica, no
finitud de estados ni ramificación finita. La raíz puede ser aceptante.

accepting_run_rejecting_accessible especializa el resultado al autómata
compilado. until_child_is_rejecting y neg_globally_child_is_rejecting
identifican las continuaciones que mantienen U positivo o G negado;
comparan la etiqueta de fórmula decodificada, no un índice particular.

accepting_run_rejecting_induction ofrece el principio utilizable en
las pruebas semánticas: para probar una propiedad de la raíz basta un
paso que la pruebe para un nodo suponiéndola para sus hijos no aceptantes.
Las llamadas recursivas por las autorreferencias U/negG quedan justificadas
por Acc, sin imponer un horizonte natural uniforme.

Alcance exacto: accesibilidad desde la raíz mediante esa relación
restringida. No se declara bien fundada toda la relación de descendencia,
ni se excluyen los ciclos aceptantes propios de G/negU.
No se construye aún una estrategia ganadora ni se demuestra soundness
temporal completo. El siguiente uso necesario es aplicar este principio
a la validez/cobertura de U para derivar su satisfacción, con la corrección
de sus operandos aportada por la inducción sobre fórmulas.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34468428209
Commit verificado: 76f65d6a082e40f74866ba06e6ccbfd3d73fd530.
Bloque introducido en 517a061f96ef2a1ee7141103c2af9b06d54aadfe.
lake build terminó correctamente (746 trabajos). La primera pasada
requirió generalizar el nodo antes de aplicar la inducción sobre Acc;
se corrigió la aplicación sin cambiar el enunciado.

Consultas #print axioms:
- until_child_is_rejecting, neg_globally_child_is_rejecting:
  propext, Quot.sound.
- inaccessible_has_predecessor, buchi_rejecting_root_accessible,
  accepting_run_rejecting_accessible, accepting_run_rejecting_induction:
  propext, Classical.choice, Quot.sound.
Las seis consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Soundness global de U positivo

run_nodes_prefix demuestra cierre por prefijos del dominio real de un árbol.
run_node_accepts extrae aceptación desde cualquier nodo real de una ejecución
válida y aceptante mediante iteración de la operación child. run_child_accepts_at
ofrece el resultado para las etiquetas de hijos de cualquier nodo.

finite_until_sound prueba:
si una ejecución del autómata finito acepta desde un índice etiquetado
U positivo, entonces ese estado del CGS satisface U, siempre que se disponga
de soundness para los dos operandos f y g en los índices correspondientes.
No se exige completeness de los operandos. Las hipótesis no incluyen
soundness de U: su autorreferencia se resuelve por la inducción sobre hijos
no aceptantes, derivada de Büchi.

La validez aporta la disyunción de transición:
- hijo silencioso para g: extraer subejecución aceptante y aplicar IH de g;
- hijo silencioso para f y cobertura box para U: aplicar IH de f, convertir
  box en movimiento y resultados, y aplicar la inducción de accesibilidad
  a cada hijo que mantiene U. until_positive_of_step compone las estrategias
  obtenidas para los sucesores y produce satisfacción de U.
La pertenencia de los tres destinos a closureCandidates justifica la
decodificación de stateIndex, sin usar la rama de reserva del índice.

finite_until_nextFragment_sound descarga las hipótesis de operandos con
el resultado previo del fragmento booleano/next. compile_until_nextOnly_sound
lleva esa implicación a la sintaxis ATL original: para f y g NextOnly,
la aceptación de compile (au A f g) implica models de esa fórmula para
todo CGS del alcance de la tesis y todo estado inicial.
Es una prueba global de soundness de esa familia de entradas, no solo
una condición local. No es todavía una equivalencia.

Pendiente: completeness de U, soundness/completeness de G y de sus
polaridades negadas, integración de las inducciones para fórmulas
arbitrarias. Correct general, correspondencia con el juego y tiempo de
construcción siguen pendientes.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34473491964
Commit verificado: 26128f8779ae75942bfd97861183c1bdc0aa870e.
Bloque introducido en 7634c3cb9cb303438a87feb740b0bf822b5d70c8.
lake build terminó correctamente (746 trabajos). Antes del resultado
se simplificó la igualdad del par en la raíz a igualdad definicional rfl.
No fue necesario modificar los enunciados ni añadir hipótesis.

Consultas #print axioms:
- run_nodes_prefix: propext.
- run_node_accepts, finite_until_sound, finite_until_nextFragment_sound,
  compile_until_nextOnly_sound: propext, Classical.choice, Quot.sound.
Las cinco consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Completeness de U positivo y corrección de U sobre operandos NextOnly

finite_until_root_iff da la equivalencia de aceptación en una raíz U
positiva. Para el caso objetivo se injerta una ejecución de g; para la
continuación se injertan una ejecución de f y las ejecuciones de U para
los resultados del movimiento elegido. La enumeración finita de
movimientos complementarios produce una familia de tamaño n+1.
Todas las subejecuciones son aceptantes; accepts_finite_family preserva
validez y Büchi al añadir la raíz. No se presume aceptación del ciclo.

UntilProgress expresa un sistema de obligaciones con estado observado
y relación de continuación. finite_until_complete_of_progress construye
la ejecución por inducción sobre Acc. until_holds_of_progress prueba,
independientemente de autómatas, que ese mismo certificado implica la
semántica de U. El certificado no modifica la definición de Holds.

El progreso se DERIVA de una estrategia ganadora:
- UntilPosition almacena estado, estrategia residual y la prueba de que
  gana U desde allí.
- UntilContinuation exige que g aún sea falso, que el siguiente estado
  sea un resultado del movimiento actual y que la siguiente estrategia
  sea exactamente strategyAfter de la anterior.
- until_positions_progress aporta f y las continuaciones ganadoras.
- residual_strategies_out reconstruye un resultado de la estrategia
  inicial a partir de movimientos y estrategias residuales coherentes.
- until_position_accessible: si Acc fallase, se elegiría una cadena infinita
  de continuaciones. El lema anterior la convierte en un resultado de la
  estrategia ganadora donde g nunca se cumple, contradiciendo strong until.
No se sustituye la estrategia en cada paso por una nueva estrategia
arbitraria. No se presupone finitud de S ni una cota temporal uniforme.

finite_until_complete cierra completeness del caso U positivo, asumiendo
solo completeness de sus operandos f/g; no mantiene una hipótesis de
progreso sin demostrar. Junto a finite_until_sound da ambas direcciones
para este constructor, pendientes únicamente de las IH de los operandos.

finite_until_nextFragment_correct descarga las IH con los resultados
anteriores. compile_until_nextOnly_correct demuestra el contrato Correct
COMPLETO para au A f g cuando f y g pertenecen a NextOnly, en todo CGS del
alcance de la tesis y en cualquier estado inicial.

Pendiente: G, las polaridades temporales negadas y la integración de
las inducciones para anidamiento temporal general. No se afirma todavía
Correct para todas las entradas ATL. La equivalencia con el juego de
aceptación y la cota de tiempo del compilador siguen siendo obligaciones
separadas.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34475672777
Commit verificado: 9ccdb508d7f53526df5e7cf1206ab8326c540a79.
Construcción por progreso introducida en 08a810e11f962cb781f12db0ab88d76de82b24ea
y validada separadamente en el run 34474808351. Derivación del progreso y
corolarios introducidos en e28360a912d95ea8c0f3cdff867d48056e534f1c.
Se explicitó la premisa semántica del corolario y se corrigió el transporte
de movimientos dependientes entre historias iguales mediante
strategyAllows_congr. No se modificaron los enunciados ni las hipótesis.
lake build terminó correctamente (746 trabajos).

Consultas #print axioms:
- residual_strategies_out: propext, Quot.sound.
- finite_until_root_iff, finite_until_complete_of_progress,
  until_holds_of_progress, finite_until_nextFragment_complete_of_progress,
  until_positions_progress, until_position_accessible, finite_until_complete,
  finite_until_nextFragment_correct, compile_until_nextOnly_correct:
  propext, Classical.choice, Quot.sound.
Las diez consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Soundness global de G positivo mediante un invariante preservado

preservingStrategy elige, en cada estado de un conjunto W, un movimiento
que mantiene todos sus resultados dentro de W. Fuera de W usa movimientos
legales por defecto. Se define dentro del tipo habitual de estrategias
sobre historias; la elección estatal es una construcción particular para
este objetivo de seguridad, no una restricción de la semántica general.

preservingStrategy_step y preservingStrategy_invariant demuestran que
cada resultado de esa estrategia permanece en W en todo instante.
globally_of_invariant obtiene Holds de G cuando todos los estados de W
satisfacen el operando. Se parte de la semántica directa de estrategias,
sin usar ag_unfold ni determinación posicional como axiomas.
No se exige finitud de S para este argumento.

finite_globally_acceptance_step extrae de la aceptación el operando
aceptado y un movimiento cuyos resultados mantienen aceptación de G.
finite_globally_sound toma como W los estados que admiten algún índice
etiquetado por la misma fórmula G con aceptación desde ese estado.
El cierre de candidatos justifica la decodificación de los destinos.
La única hipótesis semántica de inducción es soundness del operando:
no se presupone soundness de G ni una hipótesis circular sobre su ciclo.

finite_globally_nextFragment_sound descarga esa hipótesis para operandos
booleanos/next. compile_globally_nextOnly_sound expresa aceptación =>
satisfacción en la sintaxis original para ag A f con NextOnly f, sobre
todo CGS del alcance de la tesis y cualquier estado inicial.

Esto cierra soundness de esa familia, no completeness. El siguiente bloque
debe construir una ejecución posiblemente infinita desde una estrategia
ganadora de G y justificar que sus ramas satisfacen Büchi, incluidas las
ramas que continúan indefinidamente con G y las que entran en un operando.
Las polaridades negadas y la integración de anidamientos generales siguen
pendientes, al igual que la equivalencia con juegos y el coste temporal.

Validación completa a la primera:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34477051672
Commit verificado: d7d3665d95e4ced2283ded24d36349604b9ac684.
lake build terminó correctamente (746 trabajos).

Las siete consultas #print axioms de preservingStrategy_step,
preservingStrategy_invariant, globally_of_invariant,
finite_globally_acceptance_step, finite_globally_sound,
finite_globally_nextFragment_sound y compile_globally_nextOnly_sound
devuelven únicamente propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Completeness de G positivo mediante ejecuciones persistentes

PersistentRun.Plan especifica una etiqueta principal, una subejecución
lateral, una aridad finita y las continuaciones para cada posición.
nodes/label recorren listas FINITAS de índices y definen un árbol que
puede tener ramas infinitas. El hijo 0 entra en la subejecución lateral;
los hijos k+1 siguen las continuaciones. No se introduce una definición
circular ni un límite de profundidad.

nodes_parent y nodes_sibling prueban los requisitos del dominio RunTree.
root_children identifica exactamente las etiquetas de sus hijos.
PersistentRun.valid deriva la validez global de la validez de las
subejecuciones laterales y la cobertura de cada raíz principal.
PersistentRun.buchi prueba aceptación mediante inducción en el umbral
temporal solicitado: cada paso entra en una subejecución aceptante o
sigue por una raíz principal aceptante. Esto incluye las ramas que
continúan indefinidamente por G.

finite_globally_complete aplica el constructor a pares índice/estado
etiquetados G positivo que satisfacen G. El despliegue semántico probado
aporta satisfacción del operando y un movimiento que mantiene G.
La IH de completeness del operando proporciona su subejecución aceptante.
Se enumeran los movimientos complementarios finitos para las continuaciones.
Cada raíz principal está en Buchi por su etiqueta G positiva.

No se presupone aceptación de G en la construcción ni se usa una hipótesis
circular de completeness. No se exige finitud del conjunto de estados ni
profundidad finita del árbol. El único requisito semántico de inducción
es completeness del operando.

finite_globally_nextFragment_correct reúne ambas direcciones cuando el
operando pertenece al fragmento booleano/next. compile_globally_nextOnly_correct
demuestra el contrato Correct completo para ag A f con NextOnly f,
sobre todo CGS del alcance y cualquier estado inicial.

Pendiente: polaridades temporales negadas y organización de la inducción
para anidamientos temporales arbitrarios. Correct para toda ATL aún no
se afirma. Equivalencia con el juego y cota de tiempo siguen separadas.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34479110988
Commit verificado: 58e3f030a282ced3ded04587edf45ed3c4fba5d0.
Constructor introducido en f783d0d102e03538f266ddc60f78f8d368fb530a;
aplicación a G y corolarios en eca7060edf4c4a8e599154da01f665a9774a2295.
Se corrigieron dos reducciones explícitas del dominio del subárbol y
del índice válido de un hijo, sin modificar enunciados o hipótesis.
lake build terminó correctamente (746 trabajos).

Consultas #print axioms:
- PersistentRun.nodes_parent: ninguna.
- PersistentRun.nodes_sibling, PersistentRun.buchi, PersistentRun.valid,
  finite_globally_complete, finite_globally_nextFragment_correct y
  compile_globally_nextOnly_correct: propext, Classical.choice, Quot.sound.
Las siete consultas no contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Soundness global de G negado

finite_neg_globally_sound demuestra aceptación => satisfacción de G
negado en cualquier índice etiquetado por esa fórmula, suponiendo
soundness del destino negate f. La hipótesis es sobre la negación
normalizada del operando, no solo sobre f.

La prueba recorre una ejecución válida y aceptante usando
accepting_run_rejecting_induction:
- un hijo silencioso para negate f permite aplicar la IH del operando;
- en diamond, por cada movimiento recibido se obtiene una respuesta y
  un hijo de continuación con la misma etiqueta G negada. Ese hijo es
  no Büchi, por lo que la llamada recursiva está justificada.
local_globally_negative transforma la condición de cobertura semántica
en la negación de la existencia de una estrategia que mantenga f siempre.

Se conserva exactamente el orden forall movimiento recibido, exists
respuesta. No se intercambia por exists respuesta, forall movimiento,
ni se presupone una estrategia uniforme de la coalición complementaria.
El paso general no requiere finitud del conjunto de estados.

finite_neg_globally_nextFragment_sound descarga la IH porque el
fragmento booleano/next se preserva bajo negate.
compile_neg_globally_nextOnly_sound expresa el resultado en ATL original
para neg (ag A f), con NextOnly f, en todo CGS del alcance y cualquier s.

finite_globally_polarities_disjoint prueba que los índices etiquetados
G positivo y G negado no pueden aceptar simultáneamente desde el mismo
estado cuando el operando es NextFragment. Se deriva de ambas pruebas
de soundness, no de una complementación general de autómatas.

Límite: la incompatibilidad no implica exhaustividad; falta
completeness de G negado. No se ha probado que al rechazar G se acepte
automáticamente su negación. El siguiente paso debe justificar la
construcción aceptante correspondiente o una equivalencia de dualidad
global suficientemente fuerte. G/U negados y la inducción temporal
general siguen pendientes en ese alcance.

Validación completa a la primera:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34480039125
Commit verificado: 8795f1c09d21301da07387e0cf5b7b4b57f8b400.
lake build terminó correctamente (746 trabajos).

Las cuatro consultas #print axioms de finite_neg_globally_sound,
finite_neg_globally_nextFragment_sound, compile_neg_globally_nextOnly_sound
y finite_globally_polarities_disjoint devuelven únicamente
propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Completeness de G negado y complementación verificada para G/NextOnly

finite_neg_globally_root_iff demuestra la ecuación de aceptación de G
negado. En la rama silenciosa se injerta una ejecución de negate f.
En diamond se elige una respuesta POR CADA movimiento recibido y se
enumeran esos movimientos, finitos por el alcance de agentes/movimientos.
accepts_finite_family justifica la aceptación del ensamblaje.
No se intercambian los cuantificadores.

finite_neg_globally_complete se prueba por contradicción:
W es el conjunto de estados donde no se acepta el índice canónico G negado.
1. En W vale f, pues de negate f y completeness del operando se obtendría
   una ejecución aceptante por la alternativa silenciosa.
2. W es preservable por un movimiento de A. Si existiera un contramovimiento
   que forzase fuera de W, la equivalencia diamond/CounterMove y la
   doble complementación permitirían aceptar G negado. El teorema
   goranko_van_drimmelen ya demostrado da el movimiento que preserva W.
3. globally_of_invariant produce una estrategia que garantiza G f desde W,
   contradiciendo la satisfacción inicial de G negado.

La prueba usa razonamiento clásico para establecer la existencia de una
ejecución; no es un algoritmo ejecutable de construcción ni presupone
una condición global de determinación del juego. No se exige finitud de S.
Solo completeness de negate f es hipótesis de inducción; el caso G
negado no se asume ni se deriva de un supuesto de complementación.

finite_neg_globally_nextFragment_correct descarga esa IH y reúne ambas
direcciones. compile_neg_globally_nextOnly_correct prueba Correct completo
para neg (ag A f) con NextOnly f, sobre todo CGS del alcance y todo estado.

finite_globally_acceptance_complement demuestra ahora que la aceptación
del índice G negado equivale a NO aceptar el índice G positivo, cuando
ambos tienen el mismo operando NextFragment. Supera la mera incompatibilidad
de la etapa anterior. Su alcance es este caso verificado, no todos los ACG.

Pendiente: U negado y la inducción conjunta para anidamiento temporal
arbitrario. Correct global para toda ATL, la equivalencia con el juego y
el tiempo de construcción todavía no se afirman.

Validación completa a la primera:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34481932124
Commit verificado: e4bcf6e86db2d067bfb42b1a3d823d5fb1cce9ab.
lake build terminó correctamente (746 trabajos).

Las cinco consultas #print axioms de finite_neg_globally_root_iff,
finite_neg_globally_complete, finite_neg_globally_nextFragment_correct,
compile_neg_globally_nextOnly_correct y finite_globally_acceptance_complement
devuelven únicamente propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Soundness global de U negado

finite_neg_until_acceptance_step extrae de la aceptación la condición:
aceptación de negate g y, además, aceptación de negate f o cobertura
diamond de la misma obligación U negada.

finite_neg_until_sound supone únicamente soundness de negate f y negate g.
Por contradicción, toma una estrategia ganadora de U positivo y utiliza
UntilPosition, UntilContinuation y until_position_accessible, ya probados.
La inducción se hace sobre el progreso de ESA estrategia ganadora:
- si g vale ahora, contradice la aceptación del destino negate g;
- si U continúa, f vale; la alternativa negate f da contradicción;
- en la alternativa diamond, acg_diamond_coverage_iff_counterMove y la
  doble complementación dan una respuesta al movimiento de la estrategia.
  El sucesor conserva aceptación de U negado y es una continuación menor
  de la estrategia positiva. La hipótesis inductiva da contradicción.

No se exige que una rama U negada termine: su etiqueta es Büchi.
El descenso corresponde a la estrategia hipotética que gana U positivo,
no a las ramas del autómata para U negado. Se mantiene la memoria de esa
estrategia y se respeta el orden de respuesta a cada movimiento.
El argumento general no exige finitud de S ni axiomas de determinación.

finite_neg_until_nextFragment_sound descarga las IH para operandos
booleanos/next, usando el cierre de ese fragmento bajo negate.
compile_neg_until_nextOnly_sound expresa aceptación => satisfacción de
neg (au A f g) en ATL original para f,g NextOnly, en todo CGS del alcance.

finite_until_polarities_disjoint demuestra que los índices U positivo y
U negado correspondientes no pueden aceptar ambos desde el mismo estado,
para operandos NextFragment. No afirma exhaustividad ni complementación
del lenguaje antes de demostrar completeness de U negado.

Pendiente: completeness de U negado, seguida de la inducción conjunta
para anidamientos temporales generales. Correct global, equivalencia con
el juego y cota temporal del compilador siguen pendientes.

Validación completa a la primera:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34482783067
Commit verificado: 420031ccecb04b53dfa6c83c205f62cd3ab7ff0a.
lake build terminó correctamente (746 trabajos).

Las cinco consultas #print axioms de finite_neg_until_acceptance_step,
finite_neg_until_sound, finite_neg_until_nextFragment_sound,
compile_neg_until_nextOnly_sound y finite_until_polarities_disjoint
devuelven únicamente propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.


### Completeness de U negado con continuación persistente y salidas aceptantes

PersistentExit.Plan amplía la construcción de ejecuciones persistentes
con una condición de parada y una ejecución terminal cuya raíz conserva
la etiqueta principal. La ejecución terminal puede ser infinita: la
parada cierra la obligación principal, no impone finitud de sus operandos.
nodes y label se definen recursivamente sobre listas finitas de índices,
aunque el árbol resultante puede contener ramas infinitas.

En una posición sin parada, el hijo 0 entra en una ejecución lateral
aceptante y los hijos k+1 continúan la obligación principal. En una
posición de parada se utiliza exactamente la ejecución terminal.
nodes_parent/nodes_sibling justifican el dominio; tree_stop identifica
el árbol terminal; valid prueba la cobertura en todos los nodos reales.
buchi prueba que cada rama visita etiquetas aceptantes arbitrariamente
tarde: entra en una ejecución aceptante lateral/terminal o continúa por
raíces principales aceptantes. No se exige una cota de profundidad.

finite_neg_until_halt ensambla las ejecuciones de negate g y negate f
cuando ambas están disponibles. finite_neg_until_complete parte de
Holds de U negado y del despliegue semántico ya demostrado:
- siempre dispone de negate g, cuya IH proporciona la ejecución lateral;
- si vale negate f, usa la salida aceptante anterior;
- en caso contrario, POR CADA movimiento recibido elige una respuesta
  cuyo sucesor satisface de nuevo U negado, y continúa allí.

La enumeración finita de movimientos recibidos aporta los hijos.
No se intercambia forall movimiento/exists respuesta ni se presupone
aceptación de la propia obligación. Las únicas hipótesis inductivas
son completeness de negate f y negate g. Todas las raíces que continúan
tienen etiqueta U negada y pertenecen a Büchi. Se admite S infinito.
La construcción usa elección clásica; no acredita un algoritmo ejecutable.

finite_neg_until_nextFragment_correct reúne soundness y completeness
para operandos booleanos/next. compile_neg_until_nextOnly_correct
demuestra el contrato Correct para neg (au A f g), con f,g NextOnly,
en todo CGS del alcance y cualquier estado inicial.

Con esto están disponibles los pasos de soundness/completeness de los
cuatro casos temporales G, U, G negado y U negado, con sus respectivas
hipótesis sobre operandos. Falta organizar y verificar la inducción
conjunta para anidamientos temporales arbitrarios: Correct para toda ATL
todavía no se afirma. La correspondencia con juegos de aceptación y
la cota de tiempo del compilador siguen siendo obligaciones separadas.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34485164241
Commit verificado: fd5379a68fae2f0af632e63915505b1fa8364a79.
Constructor introducido en 77d0f6f637dcaaa8b35dec407c9e22a30345ec14;
aplicación a U negado en 22b137aacae5d31c8c98dc9742d56a772c2bfa7a.
Se corrigieron simplificaciones de raíces, igualdad extensional de
etiquetas de hijos y reducciones de la condición de parada. No se
modificaron los enunciados ni sus hipótesis para resolver los errores.
lake build terminó correctamente (746 trabajos).

Las nueve consultas #print axioms de PersistentExit.nodes_parent,
PersistentExit.nodes_sibling, PersistentExit.tree_stop, PersistentExit.buchi,
PersistentExit.valid, finite_neg_until_halt, finite_neg_until_complete,
finite_neg_until_nextFragment_correct y compile_neg_until_nextOnly_correct
devuelven únicamente propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.

Siguiente bloque: generalizar los pasos booleanos/next para operandos
temporales arbitrarios, y usar inducción fuerte sobre nodeCount para
descargar las IH de todos los constructores. negate_nodeCount garantiza
el descenso también para los operandos con negación normalizada.


### Integración general de soundness y completeness para toda ATL

NonTemporalRoot restringe SOLO el constructor exterior a constantes,
literales, conjunción, disyunción o next. Sus operandos pueden contener
cualquier anidamiento temporal. nonTemporalRoot_targets_decrease prueba
que todos los destinos de esas transiciones tienen tamaño menor.
finite_nonTemporalRoot_iff generaliza la ecuación de aceptación de esos
constructores sin imponer NextFragment sobre sus operandos.
finite_nonTemporal_correct_of_smaller transporta la corrección de todos
los destinos menores a la raíz, usando finite_local_step_correct.

finite_correct demuestra, para todo root, todo índice i y todo estado s:
AcceptsCGSByRunFrom C (finiteAutomaton root) i s
  iff Holds C s (candidateLabel root i).
Solo requiere Finite Agt además de los datos y propiedades de CGS.
No exige finitud de S ni una restricción de fragmento sobre la fórmula.

La inducción fuerte sobre nodeCount descarga conjuntamente soundness y
completeness. En los casos no temporales aplica el paso anterior. En G/U
positivos aplica sus lemas generales con las IH de los operandos; en
G/U negados usa las IH de negate de los operandos. negate_nodeCount
justifica que esos destinos negados siguen siendo estrictamente menores.
Los ciclos de la propia obligación temporal no se justifican por tamaño:
sus pruebas de progreso/invariantes/Büchi ya están contenidas en los
lemas temporales utilizados. No hay una hipótesis inductiva circular.

compile_correct conecta finite_correct con finite_initial_label y
normalize_correct y obtiene, PARA TODA fórmula ATL f:
Correct f (compile f).
Esto cuantifica sobre todo CGS en C.InThesisScope y todo estado inicial,
y usa la semántica models de ATL y AcceptsCGSByRunFrom del ACG construido.
Ya no quedan hipótesis sobre soundness/completeness de operandos ni
restricciones NextOnly. Los corolarios de fragmentos anteriores siguen
siendo válidos, pero ya no delimitan el alcance del resultado general.

Alcance del hito: queda demostrada la equivalencia semántica general
para el compilador y la aceptación por ejecuciones formalizados.
NO se afirma aún el teorema completo de la tesis con tiempo O(|f|).
Siguen pendientes:
- correspondencia con el juego de aceptación y, donde se requiera,
  justificación del uso de estrategias posicionales;
- cotejo final entre estos enunciados/definiciones y MAIN_REVISADO.tex;
- representación ejecutable, algoritmo y modelo de coste para O(|f|).
compile_linear_states sigue siendo una cota de número de estados,
no una cota temporal. La construcción usa elecciones clásicas.
Los axiomas y sketches antiguos no usados por esta demostración siguen
necesitando limpieza o revisión, sin formar parte de su fundamento.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34486949451
Commit verificado: b2181ee6e3b731fe99803fdb5ef32f952c0a2ad7.
Integración introducida en 88fc2b18d3b0388fef1a337a41807b6e55aaf139.
Se retiraron dos reescrituras redundantes: cases ya había sustituido la
etiqueta en el objetivo. No se cambiaron enunciados ni hipótesis.
lake build terminó correctamente (746 trabajos).

Las cinco consultas #print axioms de nonTemporalRoot_targets_decrease,
finite_nonTemporalRoot_iff, finite_nonTemporal_correct_of_smaller,
finite_correct y compile_correct devuelven únicamente
propext, Classical.choice y Quot.sound.
No contienen sorryAx ni axiomas propios del proyecto.
Persisten advertencias de estilo.

Siguiente bloque recomendado: precisar y demostrar la correspondencia
entre AcceptsCGSByRunFrom y AcceptsCGSByHistoryFrom, antes de trasladar
el resultado a la presentación del juego de aceptación y a las
condiciones posicionales que requiera el enunciado final de la tesis.


### Correspondencia local ejecución/juego y conservación de Büchi

ACGRunGame.Exit exige llegar a una etiqueta de hijo permitida o a top.
AtomRound usa las aristas reales acgE y el orden de decisiones del juego:
- silent: su sucesor forzado debe ser una salida;
- box: Accept elige un vértice de movimiento y todas las respuestas
  legales de Reject deben ser salidas;
- diamond: para cada movimiento de Reject, Accept dispone de una
  respuesta legal que conduce a una salida.

atom_round_iff_coverage demuestra la equivalencia EXACTA entre esta
condición de juego y acgAtomCoverage. La rendición de Accept a bot no
puede satisfacerla; la rendición de Reject a top sí es una salida.
No se intercambian los cuantificadores ni se introduce una elección
de movimiento común a átomos diferentes.

StateRound incluye la elección de un único modelo de la transición
antes de que Reject seleccione un átomo. state_round_iff_coverage
equivale esta ronda a evalPosBool de la cobertura.
valid_run_node_round aplica el resultado a CUALQUIER nodo real de una
ejecución válida: se dispone de un plan local que regresa a etiquetas
de sus hijos o llega a top. No exige finitud de agentes ni de estados.

top_suffix/bot_suffix prueban la absorción de los sumideros en partidas
legales. top_play_wins y bot_play_loses derivan sus resultados Büchi,
sin presuponer que una partida que entra en un sumidero se detiene.

buchi_sampling_iff prueba conservación de Büchi al muestrear instantes
estrictamente crecientes que contienen todas las visitas aceptantes.
No requiere una cota uniforme de separación entre muestras.
state_sampling_buchi_iff lo especializa al juego ACG: si una enumeración
creciente recoge todos los vértices statePos y no se alcanza top,
Büchi en el juego equivale a Büchi de los estados de autómata muestreados.
Las posiciones intermedias no aportan visitas aceptantes; los pasos
silenciosos sí cuentan cada vez que llegan a statePos.

LÍMITE: estos son componentes demostrados de la correspondencia, no
todavía la equivalencia global entre AcceptsCGSByRunFrom y
AcceptsCGSByHistoryFrom. Falta ensamblar una estrategia histórica
coherente, mantener el nodo concreto del árbol a lo largo de cada
historia y extraer una rama para toda partida compatible que no vaya a
top. También falta la dirección inversa, de estrategia a ejecución.
La hipótesis de enumeración de statePos del lema de muestreo deberá
construirse para esas partidas; no se da por supuesta en el teorema
global. Las equivalencias locales por sí solas no prueban victoria
Büchi global.

compile_correct permanece como resultado general por ejecuciones.
El tiempo O(|f|), el cotejo final con LaTeX y la relación posicional
siguen pendientes.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34489207183
Commit verificado: bf9921c8530e0cd6d562f83eadbed2dfbbe5190b.
Resultados introducidos en f7bccd11ae967358e0574acc2087f180a3e92ece.
Se corrigieron nombres eliminados al sustituir igualdades dependientes
y se explicitó la desigualdad de crecimiento de los instantes muestreados.
No se modificaron los enunciados ni las definiciones del juego.
lake build terminó correctamente (746 trabajos), incluido ATLCompilation.

Consultas #print axioms:
- buchi_sampling_iff: propext, Quot.sound.
- atom_round_iff_coverage, state_round_iff_coverage, valid_run_node_round,
  top_play_wins, bot_play_loses, state_sampling_buchi_iff:
  propext, Classical.choice, Quot.sound (choice se imprime sin prefijo
  dentro del namespace con open Classical).
Las siete consultas no contienen sorryAx ni axiomas propios.
compile_correct sigue auditado con propext, Classical.choice, Quot.sound.
Persisten advertencias de estilo.


### Estrategia histórica global extraída de una ejecución aceptante

GameMemory.scan reconstruye una memoria explícita recorriendo los
vértices observados. strategy usa h ++ [v], de acuerdo con la convención
de HistoryStrategy. scan_play_prefix y strategy_on_play prueban que la
memoria reconstruida coincide con trace sobre toda partida.
strategy_valid exige legalidad en todas las historias, e invariant
transporta una propiedad a TODOS los prefijos de cada partida compatible,
distinguiendo correctamente al dueño de cada vértice.

La instancia ACGRunGame conserva como memoria un Node r, es decir, una
dirección concreta de un nodo real del árbol. Safe expresa la obligación
correspondiente a cada fase: etiqueta actual en statePos, cobertura del
modelo/átomo y testigos de movimientos en los vértices de elección.
NextSafe exige que una llegada a statePos esté cubierta por un HIJO del
nodo anterior. advance elige ese hijo y conserva la memoria en los pasos
intermedios; la elección depende de la dirección anterior, no únicamente
de su etiqueta.

safe_acc_move y safe_rej_move prueban la preservación para las decisiones
de ambos jugadores. chooseMove usa estos testigos cuando se cumple el
invariante, y un movimiento legal por defecto en las demás historias.
runStrategy_valid demuestra legalidad global.
runStrategy_invariant y runStrategy_nextSafe se aplican a todas las
partidas compatibles desde la raíz. runStrategy_state_arrival prueba
que cada nueva visita a statePos extiende la dirección con un índice de
hijo; runStrategy_avoids_bot excluye el sumidero perdedor.

Para cerrar Büchi, phase asigna rangos 4/3/2/1 a las fases de cada ronda.
phase_drop impide permanencia infinita entre visitas a statePos en una
partida que evita los sumideros. nonsink_future_state obtiene una visita
futura desde cualquier instante. Se elige el primer instante siguiente
mediante Nat.find, y trace_stays_between_states conserva el mismo nodo
entre esas visitas. Las direcciones muestreadas forman una RunBranch
REAL del árbol, empezando en su raíz y avanzando exactamente por hijos.
Su aceptación implica visitas Büchi arbitrariamente tardías en el juego.
Si la partida alcanza top, top_play_wins resuelve el otro caso.

runStrategy_wins demuestra que la estrategia construida es ganadora con
historia a partir de una ejecución válida Y aceptante. run_implies_history
concluye, para cualquier ACG y estado inicial:
AcceptsCGSByRunFrom C M q s → AcceptsCGSByHistoryFrom C M q s.
No se exige finitud de agentes, de estados ni del autómata para esta
dirección. No se presupone determinación posicional ni se identifica
memoria del árbol con una estrategia dependiente solo del estado del CGS.

ALCANCE: queda cerrada la dirección ejecución → estrategia histórica.
La inversa estrategia histórica → ejecución sigue pendiente, junto con
el enlace posicional que requiera la tesis, el cotejo final con LaTeX y
el tiempo de construcción. compile_correct sigue siendo la equivalencia
general de ATL con aceptación por ejecuciones.

compile_history_complete conecta el resultado con compile_correct:
para toda fórmula ATL f y todo CGS del alcance, models C s f implica
AcceptsCGSByHistoryFrom del autómata compile f desde su raíz y s.
Es completeness para el juego con historia; no afirma todavía el
sentido juego → satisfacción.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34523214539
Commit verificado: e13c412567c607b28df7fd301e95abae90b58467.
Memoria genérica introducida en 250aeb6f83f10bf0b33c677022c69d152ad6cd76;
instancia ACG en fb99f71b7b187ad88952023a09502a7f4ee97699;
cierre global en d2218f2f7bfcf55563449deb7f18c7e647a25881;
corolario ATL en a1ca3b60a68348667a498fa097bbb9f5e280710e.
Se corrigió el formato de un comentario de namespace y se explicitaron
tipos y minimalidad de la siguiente visita a statePos. No se cambiaron
enunciados ni se añadieron hipótesis matemáticas para resolver errores.
lake build terminó correctamente (746 trabajos).

Las 18 consultas nuevas #print axioms:
- GameMemory.scan_play_prefix y strategy_on_play: propext, Quot.sound.
- GameMemory.strategy_valid: ninguna.
- GameMemory.invariant, las 13 consultas del bloque nuevo ACGRunGame y
  ATLCompilation.compile_history_complete: propext, Classical.choice,
  Quot.sound.
Ninguna contiene sorryAx ni axiomas propios del proyecto.
compile_correct también sigue auditado con los tres axiomas estándar.
Persisten advertencias de estilo.

Siguiente bloque: demostrar estrategia histórica ganadora => ejecución
aceptante, conservando el historial consultado por la estrategia y
justificando el dominio y la ramificación del árbol construido. No basta
con volver a utilizar las equivalencias locales sin esa construcción.


### Preparación de la dirección estrategia histórica → ejecución

GameHistory.after y afterHistory conservan los vértices previos en cada
consulta a la MISMA estrategia. prepend_consistent conecta partidas
sufijo con partidas completas; prepend_buchi_iff prueba que un prefijo
de un vértice no altera Büchi. winning_after_edge y winning_after_history
demuestran que la estrategia residual sigue siendo ganadora tras una
arista compatible y tras cualquier historia finita Reach, respectivamente.

consistent_play_exists construye una partida infinita compatible para
cualquier estrategia histórica legal desde cualquier vértice. Evita
usar victoria vacuamente por ausencia de partidas; no requiere finitud
de la arena. ACGHistoryRun.bot_not_winning usa esa existencia y
bot_play_loses para excluir el sumidero perdedor.

evalPosBool_finite_support prueba que cada modelo que satisface una
fórmula booleana positiva contiene una lista FINITA de átomos suficiente
para satisfacerla. No se presupone que el modelo original ni el conjunto
de átomos sean finitos. La lista puede contener repeticiones; no se
afirma minimalidad ni una cota temporal de su construcción.

winning_state_model identifica el modelo H realmente escogido por sigma
y la estrategia residual que gana desde ese vértice modelPos.
winning_state_finite_model extrae una lista xs contenida en H que sigue
satisfaciendo delta y obtiene las estrategias ganadoras residuales en
cada átomo seleccionado. IMPORTANTE: esas estrategias retienen el
vértice modelPos s H ORIGINAL en su historia. La selección finita para
el árbol no sustituye H en el historial observado por sigma.

winning_atom_coverage demuestra la cobertura necesaria por configuraciones
aceptadas con historia, para silent, box y diamond. Cada continuación usa
la estrategia residual que conserva los vértices anteriores. En box se
mantiene un movimiento para todas las respuestas; en diamond la respuesta
depende del movimiento recibido. La opción bot queda excluida por su
imposibilidad de victoria. history_acceptance_root_condition reúne esta
información en la condición booleana de la transición.

ALCANCE: se han demostrado continuaciones ganadoras y extracción local
finita para la construcción inversa. Todavía NO se afirma
AcceptsCGSByHistoryFrom → AcceptsCGSByRunFrom. Falta desplegar todas las
rondas en un único árbol, enumerar sus hijos donde corresponda y probar
que cada rama infinita corresponde a una partida compatible con la
estrategia original. La condición local por sí sola no acredita Büchi
global, ni autoriza a escoger estrategias ganadoras inconexas en cada
nuevo nodo reiniciando sus obligaciones temporales.

La dirección ejecución → estrategia histórica, compile_correct y
compile_history_complete siguen siendo resultados verificados previos.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34571876793
Commit verificado: bd84279fd9632141864640f03f9319deb609b62a.
Continuaciones introducidas en 24ab3cb47759beae27a9d577abe08f113ad3b913;
selección finita en ae8fe5de19a21f07c901bb2548f6d19fe15f1406;
extracción ACG en fa23a45c8a8be580ef58ec46d60f9e4417148b34.
Se explicitó la evaluación de un átomo y se probaron por extensionalidad
las igualdades de estrategias residuales al concatenar historias.
No se modificaron los enunciados ni se añadieron hipótesis.
lake build terminó correctamente (746 trabajos).

Las once consultas nuevas #print axioms:
- evalPosBool_finite_support: propext, Quot.sound.
- GameHistory.prepend_consistent: propext.
- prepend_buchi_iff, winning_after_edge, winning_after_history,
  consistent_play_exists y los cinco resultados nuevos ACGHistoryRun:
  propext, Classical.choice, Quot.sound.
Ninguna contiene sorryAx ni axiomas propios del proyecto.
compile_correct y compile_history_complete mantienen la auditoría
con los tres axiomas estándar. Persisten advertencias de estilo.

Siguiente bloque: construir nodos con prefijos compatibles de la estrategia
original, enumerar las continuaciones de cada ronda y desplegar el árbol.
La demostración de Büchi deberá convertir cada rama en una partida de
esa misma estrategia, conservando todos los vértices intermedios.


### Rondas completas con la historia original y nodos del futuro árbol

GameHistory.Segment representa un segmento finito legal y compatible con
sigma, conservando la historia ABSOLUTA en cada consulta. Su lista
contiene los vértices de salida y excluye el destino final.
Segment.reach permite prolongar un prefijo Reach; Segment.append permite
concatenar segmentos sin cambiar ni reiniciar la estrategia.

ACGHistoryRun.StateHistory almacena la historia completa, la etiqueta
(q, s) y la prueba de alcanzabilidad desde el inicio de una misma sigma.
rootStateHistory construye la raíz. Round certifica un segmento completo
de tres o cuatro aristas, incluyendo su estado de origen y excluyendo
el destino. Todos los vértices interiores quedan fuera del conjunto
Büchi del juego. extendStateHistory construye un nuevo nodo conservando
el prefijo completo; round_progress demuestra que su longitud crece.

reachable_not_bot excluye bot en cualquier prefijo compatible de una
estrategia ganadora. winning_atom_segments resuelve silent en una
arista y box/diamond en dos, con el orden exacto de movimientos:
box fija el movimiento elegido por sigma antes de toda respuesta;
diamond consulta sigma después de registrar el movimiento recibido.
Se conservan también los vértices modelPos y de elección de movimientos.

state_round_support prueba que cada StateHistory alcanzable bajo una
sigma ganadora dispone de una lista finita de átomos que satisface delta
y cuya cobertura está respaldada por rondas completas de ESA sigma.
La lista finita se extrae del modelo H original; el historial continúa
incluyendo modelPos s H, sin sustituirlo por el modelo podado.

ALCANCE: están construidos los nodos con historia y certificados de
extensión por rondas. Todavía NO hay un RunTree global ni un teorema
AcceptsCGSByHistoryFrom → AcceptsCGSByRunFrom. La finitud de la lista de
átomos no equivale por sí sola a finitud de hijos: queda seleccionar y
enumerar las respuestas a movimientos (usando finitud de agentes donde
corresponda), desplegar el dominio del árbol y demostrar que cada rama
genera una partida infinita compatible con sigma. La ausencia de visitas
Büchi intermedias y el crecimiento de los prefijos preparan ese último
argumento, pero no lo sustituyen.

No se han añadido hipótesis de finitud para estos lemas de segmentos y
rondas. No se afirma determinación posicional ni tiempo O(n).
compile_correct y compile_history_complete conservan su alcance previo.


Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34573531578
Commit verificado: 3b4f3e913784c210d819c74dc1e3c789f2d25fcf.
Segmentos introducidos en 5931b435da06b122a824395cc14255da8735e11a;
rondas y nodos introducidos en 80d8d189bc61954a305639540d2643dbe4eb18e2.
Se explicitó el parámetro de vértice inicial, se ajustó la eliminación
de pertenencia a listas y se tiparon las aristas mediante la proyección
E de la arena para que Lean pudiera inferir sus destinos al componer
segmentos. No se cambiaron los enunciados ni se añadieron hipótesis
matemáticas para resolver los errores de elaboración.
lake build terminó correctamente (746 trabajos).

Las seis consultas nuevas #print axioms:
- GameHistory.Segment.reach y Segment.append: propext.
- ACGHistoryRun.reachable_not_bot, winning_atom_segments, round_progress
  y state_round_support: propext, Classical.choice, Quot.sound.
Ninguna contiene sorryAx ni axiomas propios del proyecto.
compile_correct y compile_history_complete mantienen su auditoría
con los tres axiomas estándar. Persisten advertencias de estilo.

Siguiente bloque: seleccionar familias finitas de hijos con sus
certificados Round, enumerarlas y desplegar el RunTree. A continuación,
concatenar los segmentos de cada rama y transferir Büchi desde la
partida de la estrategia original.


### Familias finitas de hijos y despliegue de una ejecución válida

ACGHistoryRun.atom_finite_labels demuestra que la cobertura de un átomo
por etiquetas permitidas admite una lista finita de esas etiquetas,
suponiendo Finite Agt. Se usa finite_coalition_moves y una enumeración
por Fin n de los movimientos complementarios. En box se mantiene un
único movimiento ante todas las respuestas; en diamond la respuesta
puede depender del movimiento recibido. No se impone finitud de S, Q
ni del predicado de etiquetas permitidas.

transition_finite_labels extiende el resultado por inducción a cualquier
fórmula booleana positiva: top permite una lista vacía; la conjunción
concatena listas y la disyunción selecciona un lado satisfecho.
Las listas pueden contener duplicados. No se afirma minimalidad,
decidibilidad ni una cota temporal para esta selección clásica.

ChildFamily almacena una aridad natural, hijos indexados por Fin arity,
un segmento chunk por hijo, su certificado Round, la igualdad history_eq
que prolonga el historial del padre y la cobertura de la transición por
las etiquetas de esos hijos. child_family_exists obtiene esa familia
desde una estrategia histórica ganadora y un StateHistory alcanzable.
chosenChildFamily fija una elección para cada nodo. Todas las rondas
siguen perteneciendo a la MISMA estrategia original; no se escogen
estrategias ganadoras nuevas para los hijos. Se admite aridad cero.

FiniteUnfold, en Automata.lean, despliega cualquier sistema con familias
finitas de hijos en un RunTree indexado por listas de naturales.
walk reconoce las direcciones válidas. walk_append y walk_snoc describen
la concatenación de direcciones; child_exists_iff justifica el cierre
por padres y hermanos. label_at y child_labels identifican exactamente
las etiquetas del nodo y de sus hijos. No se necesita finitud global
del espacio de nodos ni de etiquetas para este constructor.

unfoldedRun instancia el constructor con los StateHistory y las
chosenChildFamily de sigma. unfoldedRun_valid demuestra:
validACGRunFrom C M q s (unfoldedRun C M sigma q s hw).
Es decir: ya existe un árbol completo, con raíz correcta, dominio de
árbol correcto y TODAS las transiciones ACG satisfechas.

ALCANCE: se cierra la construcción de una EJECUCIÓN VÁLIDA a partir de
una estrategia histórica ganadora, con Finite Agt. Todavía NO se afirma
que la ejecución sea aceptante: falta concatenar los segmentos de cada
rama infinita, demostrar que definen una partida infinita compatible con
sigma y transferir Büchi. Por tanto, la implicación global
AcceptsCGSByHistoryFrom → AcceptsCGSByRunFrom sigue pendiente hasta ese
último argumento. El enlace posicional, el cotejo final con LaTeX y el
tiempo lineal mantienen su estado pendiente.


Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34575161862
Commit verificado: 43bebef6e7e6db7f43331e7bf44b20df3857d516.
Familias finitas introducidas en 7e14f89c7e59fdf71ef38ac5628bf394f169b47d;
constructor general en f4f985448de0da57c00cc17c9b6a5677c3a16e04;
instancia ACG y validez en c5c1f9cbcd51a4df8c70f144af6f7d7b820a56c9.
Se explicitó la reducción de cobertura silent y se renombró el campo
prefix como history_eq porque prefix es una palabra reservada de Lean.
No se cambiaron los enunciados matemáticos ni se añadieron hipótesis
para solventar los errores de compilación.
lake build terminó correctamente (746 trabajos).

Las siete consultas nuevas #print axioms:
- FiniteUnfold.walk_append: propext.
- FiniteUnfold.child_exists_iff y child_labels: propext, Quot.sound.
- ACGHistoryRun.atom_finite_labels, transition_finite_labels,
  child_family_exists y unfoldedRun_valid: propext, Classical.choice,
  Quot.sound.
Ninguna contiene sorryAx ni axiomas propios del proyecto.
compile_correct y compile_history_complete mantienen su auditoría
con los tres axiomas estándar. Persisten advertencias de estilo.

Siguiente bloque: demostrar acceptingACGRun M (unfoldedRun ...).
Para ello, reconstruir a partir de cada RunBranch la sucesión de
StateHistory; usar ChildFamily.history_eq, Round y round_progress para
concatenar los segmentos en una partida infinita de sigma; relacionar
las visitas Büchi de esa partida con las etiquetas de la rama.
Una vez probado, unirlo a unfoldedRun_valid para cerrar la dirección
estrategia histórica ganadora => ejecución aceptante.


### Cierre de Büchi y equivalencia global con estrategias históricas

FiniteUnfold.branchState recupera el estado del sistema en cada nodo de
una rama. branchState_root identifica la raíz y branchState_step prueba
que cada sucesor es uno de los hijos realmente seleccionados.

GameHistory.prependList conserva un prefijo finito completo.
prependList_prefix identifica su lista de vértices; prependList_buchi_iff
prueba que añadir ese prefijo no altera Büchi. Reach.to_segment y
Segment.prepend_consistent permiten adjuntar una continuación infinita
sin reiniciar las consultas a la estrategia. Reach.infinite_extension
demuestra que cada historia compatible de una estrategia legal tiene
una extensión infinita con ese prefijo exacto.

BranchHistory recupera de cualquier rama del árbol sus StateHistory y
sus segmentos Round, con las igualdades de raíz, etiquetas e historias.
length_bounds demuestra 3*n <= longitud(historia_n) <= 4*n;
histories_nested demuestra que todo historial posterior prolonga los
anteriores. prefix_extension garantiza continuaciones compatibles de
cada prefijo, pero por sí solo NO era suficiente para cerrar la rama.

GameHistory.coherent_limit construye una misma partida infinita a partir
de partidas que coinciden en intervalos iniciales crecientes. La prueba
verifica tanto las aristas legales como el historial exacto consultado
por sigma en cada paso. map_prefix_agree y range_tail justifican la
coincidencia de los prefijos y sus intervalos de índices.

BranchHistory.common_play aplica ese límite a la rama: obtiene UNA
partida compatible con la estrategia original que realiza TODOS sus
historiales. No se intercambia indebidamente forall n, exists partida
por exists partida, forall n; ese intercambio se justifica mediante
coherencia y crecimiento no acotado.

BranchHistory.buchi transfiere la victoria de esa partida a los estados
de la rama. Si desde algún índice no hubiera estados Büchi, todos los
vértices de los segmentos posteriores quedarían fuera de acgBuchiSet:
las cabeceras por esa hipótesis, los interiores por Round. Una visita
Büchi de la partida común, posterior a ese prefijo, contradice la
descomposición en esos segmentos. Así se prueba Büchi global, no solo
una condición local sobre hijos.

unfoldedRun_accepting demuestra acceptingACGRun del árbol completo.
Junto con unfoldedRun_valid, history_implies_run cierra:
AcceptsCGSByHistoryFrom C M q s -> AcceptsCGSByRunFrom C M q s,
suponiendo Finite Agt, sin exigir finitud de S ni de Q.

history_iff_run combina ambas direcciones:
AcceptsCGSByHistoryFrom C M q s <-> AcceptsCGSByRunFrom C M q s.
La dirección ejecución -> estrategia histórica ya estaba demostrada;
la inversa es el nuevo cierre global.

ATLCompilation.compile_history_correct aplica esta equivalencia a la
traducción y a compile_correct. Para toda fórmula ATL f y CGS del alcance:
AcceptsCGSByHistoryFrom C (compile f).automaton (compile f).automaton.q0 s
<-> models C s f.
Por tanto, soundness y completeness están demostrados tanto por
ejecuciones como por juegos con estrategias HISTÓRICAS.

ALCANCE: queda cerrado el enlace global ejecución/juego histórico.
NO se identifica todavía con AcceptsCGS, cuyo nombre antiguo denota
estrategias posicionales. Siguen pendientes ese enlace posicional donde
la presentación de la tesis lo requiera, el cotejo final con LaTeX,
el tratamiento del material/axiomas heredados fuera de las pruebas
auditadas y la demostración algorítmica del tiempo O(|f|).
La cota lineal de estados continúa probada, sin sustituir la prueba
de tiempo. Este cierre no cambia el alcance de los CGS de la tesis.


Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34577759824
Commit verificado: 294144e965cab139f7b7d31bebabd241522c1868.
Recuperación de ramas: 654cbc9f91122a0958b78385551ba998c82a5f2e.
Extensiones infinitas: 089cae105daf42d57b04eb25adf4b4674f48d8d5.
Historias de rama: e25d8f30b080663c21d5c89a8c2b11fb06760e90.
Partida límite: be1ab418f4e928334deed362fcc59b0c1f9fa830.
Transferencia Büchi y enlace global: 1f48db9d89b034415c36a4c0bfb273644ae90f90.
Teorema ATL para juegos históricos: b8a9d007eab6c651a7d1401dff56b82d4d75e11c.
Se explicitó el estado recuperado al simplificar el índice de hijo,
la concatenación de una lista vacía y la aplicación de la función de
etiquetado antes de reescribir la visita Büchi. No se cambiaron los
enunciados ni se añadieron hipótesis para corregir estos errores.
lake build terminó correctamente (746 trabajos).

Las veinte consultas nuevas #print axioms:
- GameHistory.prependList_prefix, Reach.to_segment y map_prefix_agree:
  propext.
- GameHistory.Segment.prepend_consistent y coherent_limit:
  propext, Quot.sound.
- Las dos consultas FiniteUnfold.branchState_*, las otras tres consultas
  GameHistory (prependList_buchi_iff, Reach.infinite_extension, range_tail),
  las nueve consultas nuevas ACGHistoryRun y compile_history_correct:
  propext, Classical.choice, Quot.sound.
Ninguna contiene sorryAx ni axiomas propios del proyecto.
compile_correct y compile_history_complete mantienen también su auditoría
con los tres axiomas estándar. Persisten advertencias de estilo.

Siguiente decisión de alcance: contrastar la noción histórica ya
verificada con la noción posicional utilizada en la presentación final
de la tesis y completar el enlace que corresponda. El tiempo lineal y
el cotejo final de enunciados Lean/LaTeX siguen como obligaciones separadas.


## Estrategias posicionales: soundness, rangos y ramificación finita (11 de septiembre)

Se han añadido tres piezas sin alterar las definiciones de aceptación:

- Games.lean: BuchiProgress.buchi_of_descent demuestra que un rango natural
  estrictamente decreciente en cada paso cuyo origen está fuera de Büchi
  obliga a visitar Büchi infinitamente a menudo. No requiere arena finita
  ni cota global del rango.
- BuchiProgress.Certificate contiene una región, un rango y pruebas de
  cierre/progreso: en vértices de Accept existe un sucesor adecuado; en
  vértices de Reject todos los sucesores son adecuados.
  Certificate.strategy, strategy_spec, strategy_valid, invariant, wins y
  winning_region construyen y justifican una única estrategia posicional
  ganadora desde toda posición de la región. En Büchi no se exige descenso,
  pero sí permanencia en la región.
- ACG.lean: acg_positional_implies_run_from deriva aceptación por ejecuciones
  a partir de victoria posicional; acg_accepts_of_progress_certificate
  conecta el certificado con AcceptsCGS.
- ATLCompilation.lean: compile_positional_sound y
  compile_positional_sound_initial cierran la dirección de soundness para
  el predicado posicional original y cualquier fórmula ATL del alcance.

Arena.FinitelyBranching distingue finitud de sucesores y finitud de la arena.
finite_subtype_of_cover demuestra un auxiliar de cobertura finita.
finite_strategic_atoms y acg_arena_finitely_branching prueban que, con agentes
y estados del autómata finitos, cada vértice del juego ACG tiene finitos
sucesores. No se exige finitud de estados del CGS. Los modelos booleanos
siguen siendo los predicados originales sobre átomos; no se modifica el juego.

Posicional significa depender del vértice completo del juego (por ejemplo,
(q,s), o un vértice intermedio con su movimiento), no solamente de s.

Obligación pendiente concreta: construir un certificado de progreso a partir
de victoria histórica en las arenas pertinentes y deducir histórica ->
posicional. La ramificación finita es una herramienta para ese paso, no su
demostración. No se ha añadido un axioma de existencia de certificados ni
se presenta compile_positional_sound como una equivalencia.

Validación: commit de código 983280c7481d95976cfbc687cb73e6f73c4b535b,
GitHub Actions 34583154978, trabajo 103211161219: lake build completado
correctamente (748 tareas). Las 13 auditorías nuevas mediante #print axioms
solo muestran propext, elección clásica y Quot.sound; ninguna depende de
sorryAx ni de axiomas matemáticos heredados. Esto certifica las proposiciones
enunciadas, no la existencia aún pendiente del certificado ni el tiempo O(|f|).


## Cierre del enlace histórico-posicional mediante etapas finitas (11 de septiembre)

BuchiProgress.HistoricalRegion es el conjunto de vértices desde los que
existe una estrategia histórica ganadora de Büchi. historical_acc_closed
prueba que Accept puede mantenerse en esa región y historical_rej_closed
que todos los sucesores de Reject permanecen en ella.

Stage A W F n v describe alcance de F en a lo sumo n pasos permaneciendo
en W. La etapa cero es W intersección F; las siguientes añaden predecesores
existenciales de Accept y universales de Reject. stage_region, stage_succ
y stage_mono justifican pertenencia y monotonía.

certificateOfStages construye el rango como el mínimo índice de etapa
de cada vértice de W. Fuera de F ese rango disminuye bajo una elección de
Accept y ante todos los movimientos de Reject. Dentro de F se conserva W
sin imponer descenso. La prueba permite rangos no acotados globalmente.

successors_stage_bound usa ramificación finita para convertir un índice
de etapa por sucesor en una cota común para los sucesores de UN vértice.
No impone una cota global ni finitud del conjunto de vértices.

outside_successor demuestra que, si una posición históricamente ganadora
no pertenece a ninguna etapa, existe un sucesor compatible con la misma
estrategia que tampoco pertenece a ninguna. En Accept se usa exactamente
su movimiento prescrito. En Reject se aplica el argumento de cota finita.

OutsideNode conserva la historia completa, el vértice actual, la victoria
de la estrategia residual original y la ausencia de etapa. OutsideNode.next
prolonga esa historia por una arista compatible. outsideChain y outside_play
construyen UNA partida infinita de la estrategia inicial, verificando que
cada consulta recibe el prefijo correcto. Esta partida evita F en todos
sus vértices, pues un vértice ganador de F pertenece a la etapa cero.

historical_has_stage contradice esa partida usando la victoria Büchi.
Así demuestra existencia de un índice finito para todo vértice ganador.
historicalCertificate instancia el certificado, y
historical_implies_positional / historical_iff_positional cierran el enlace
en cualquier arena de ramificación finita.

acg_history_iff_positional_from aplica el resultado a los juegos ACG con
agentes y estados del autómata finitos. acg_positional_iff_run_from lo une
a la correspondencia por ejecuciones ya demostrada. No se exige finitud
de estados del CGS ni se modifica el juego o su condición de aceptación.

compile_positional_correct y compile_accepts_iff conectan finalmente el
compilador ATL con el predicado posicional original AcceptsCGS. Todas las
fórmulas ATL están incluidas, con cualquier anidamiento y desde cualquier
estado (o desde C.s0 en la versión inicial). La finitud del autómata viene
de sus índices Fin stateCount; la finitud de agentes de C.InThesisScope.

Alcance: se cierra la equivalencia semántica posicional del compilador Lean.
No se demuestra todavía tiempo de construcción O(|f|), no se convierte
el compilador no computable en un algoritmo ejecutable y no se elimina
el pendiente de cotejo final con el LaTeX. El teorema de ambos jugadores
BuchiPositionalDeterminacy sigue siendo una obligación distinta y más amplia.

Validación completa:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34589956035
Commit verificado: c35340abdef33511fea84322d31b47fc22047f3e.
Trabajo: 103232716348. lake build completado correctamente (748 tareas).

Las 16 auditorías nuevas mediante #print axioms muestran:
- stage_mono: propext.
- Las otras 15: propext, elección clásica y Quot.sound.
No contienen sorryAx ni axiomas matemáticos heredados del proyecto.
compile_accepts_iff y compile_positional_correct están incluidos en esas
auditorías. Persisten advertencias de estilo del repositorio.

Las correcciones de elaboración eliminaron una hipótesis de desigualdad
redundante antes de la inducción y explicitaron la proyección del sucesor
elegido antes de simplificar la concatenación de la historia. No se
cambiaron los enunciados ni se añadieron hipótesis para compilar.

Siguiente bloque recomendado: cotejar el contrato semántico ya cerrado
(semántica ATL, alcance CGS, delta y aceptación Büchi, índices y estados
auxiliares) con MAIN_REVISADO.tex. Mantener como trabajo separado la
especificación de un algoritmo efectivo y su modelo de coste para O(|f|).



## Cotejo de fidelidad con la tesis revisada

Informe: [THESIS_LEAN_FIDELITY_AUDIT.md](THESIS_LEAN_FIDELITY_AUDIT.md).

Se recuperó MAIN_REVISADO.tex v0.19 del ZIP revisado y se comparó con el
commit c35340abdef33511fea84322d31b47fc22047f3e. El informe fija hashes
de las fuentes y documenta las definiciones, todas las reglas delta,
Büchi, los estados y las diferencias en las pruebas.

El resultado semántico coincide con el objetivo de la tesis. No se
modificaron el LaTeX ni el código Lean. La auditoría es de correspondencia
y no sustituye las pruebas del núcleo ni certifica cada lema auxiliar.

Se concreta el siguiente trabajo: clausura declarativa mínima y
equivalencia por ejecuciones del autómata de fórmulas con finiteAutomaton.
Ya están demostradas finite_initial_label, finite_delta_labels y
finite_buchi_label. El algoritmo efectivo por ocurrencias y su coste
continúan pendientes; el compilador no computable actual no es ese
algoritmo. También se documentan las opciones de rendición de la arena
y las pruebas alternativas de completeness para U positivo y G negativo.


## Clausura mínima del texto y autómata sobre fórmulas

ChildrenIn expresa las obligaciones sobre argumentos inmediatos de la
sintaxis normalizada Form. ClosureRules exige cierre bajo negación
normalizada, argumentos, y las dos continuaciones next de cada G/U
positivo. La parte positiva de una modalidad negativa se recupera por
negación normalizada, dado que el signo está integrado en Form.

DeclarativeClosure root es la intersección de TODOS los conjuntos que
contienen root y cumplen ClosureRules. Esta definición no utiliza
closureCandidates y expresa la clausura mínima de def:atl-tree-closure.

candidates_closed demuestra que la enumeración satisface las reglas.
candidates_subset_of_closed prueba que no introduce fórmulas ajenas a
ningún conjunto con esas propiedades. declarativeClosure_iff_candidates
combina ambas direcciones, para toda fórmula normalizada y toda candidata.

FormulaState root es el subtipo de fórmulas pertenecientes a esa clausura.
formulaProjection lleva cada índice a su fórmula con prueba de pertenencia.
formulaProjection_surjective prueba que no falta ninguna fórmula del texto.
formulaState_finite demuestra finitud sin requerir igualdad decidible de
coaliciones ni eliminar duplicados de la enumeración.

formulaAutomaton tiene estados FormulaState, raíz root, transiciones
tomadas de deltaSpec y aceptación buchiSpec. formulaTarget convierte
destinos a ese subtipo; su valor por defecto no se necesita en destinos
reales, como certifica formulaProjection_stateIndex y el cierre de destinos.

formulaAutomaton_initial, formulaAutomaton_transition y
formulaAutomaton_buchi demuestran que proyectar el autómata indexado
conserva exactamente raíz, fórmulas de transición y aceptación.
La proyección puede identificar índices distintos con la misma fórmula.

ALCANCE: se cierra la identificación de la clausura y la correspondencia
estructural entre los dos autómatas. Aún no se ha demostrado el teorema
global de proyección y levantamiento de ejecuciones entre ellos; no se
da por concluido solo por las identidades locales. El teorema semántico
ya verificado sigue enunciado sobre finiteAutomaton/compile.

Siguiente paso: transportar ejecuciones aceptantes en ambas direcciones,
duplicando ramas cuando varias obligaciones indexadas correspondan al
mismo hijo de fórmulas. Después enunciar corrección para formulaAutomaton.
La alineación de pruebas del LaTeX y el constructor efectivo con coste
seguirán como tareas posteriores.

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


## Equivalencia global de ejecuciones y teorema sobre fórmulas

relabelRun conserva exactamente el dominio de un árbol y reemplaza la
componente de autómata de cada etiqueta. eval_map_image demuestra que
la imagen de un soporte satisface la transición proyectada, incluso si
el mapa identifica átomos; utiliza positividad y no exige inyectividad.
relabelRun_child y relabelRun_coverage conservan hijos y testigos de
silent, box y diamond. relabelRun_valid prueba todas las transiciones.
relabelRun_accepting mantiene las mismas ramas infinitas y transfiere
cada visita Büchi. accepts_map reúne el transporte global.

indexed_run_implies_formula_run aplica este transporte a formulaProjection.
No se descartan ramas adicionales de la ejecución original ni se introduce
una restricción nueva sobre los árboles.

La dirección inversa aprovecha una propiedad específica del compilador:
todos sus destinos usan stateIndex root q, un representante fijo de q.
formulaEmbedding selecciona ese representante para cada FormulaState.
formulaProjection_embedding prueba que la proyección lo recupera.
formulaEmbedding_transition prueba que esta elección preserva EXACTAMENTE
las transiciones en la dirección contraria; no basta la sobreyectividad
de formulaProjection. formulaEmbedding_initial y formulaEmbedding_buchi
resuelven raíz y aceptación.

formula_run_implies_indexed_run aplica el mismo transporte global a
formulaEmbedding. Por esa propiedad especial no es necesario duplicar
ramas: se conserva el árbol. Esto actualiza la previsión anterior de
usar el levantamiento general con copias; esa previsión no era una
obligación para este compilador con representantes fijos.
No se concluye que el constructor eficiente por ocurrencias, aún no
formalizado, tenga automáticamente esta misma propiedad.

formula_indexed_run_iff demuestra equivalencia de aceptación por
ejecuciones desde las raíces declaradas y cualquier estado del CGS.
Su prueba usa SOLO los dos transportes, no la semántica ATL ni
finite_correct. Tampoco necesita finitud de agentes.
Por tanto, no se ha sustituido el transporte solicitado por una
comparación indirecta de dos teoremas semánticos.

formulaAutomaton_correct transfiere soundness/completeness a cualquier
estado-fórmula de la clausura, bajo Finite Agt.
formula_compile_run_correct incorpora normalize_correct para toda
entrada ATL y cualquier estado CGS.
formula_compile_accepts_iff conecta el resultado con AcceptsCGS
posicional mediante la equivalencia juego/ejecución ya demostrada.
La finitud de FormulaState se obtiene de la clausura; S puede ser infinito.

Se cierra así el pendiente de representación semántica entre fórmulas
de la clausura e índices del compilador. Quedan la alineación editorial
de las pruebas del LaTeX con los argumentos Lean, los lemas adicionales
del texto que no se usaron, el material heredado y el constructor
efectivo con su prueba de coste. El LaTeX todavía no se ha reescrito en
esta etapa y no se afirma que todos sus lemas estén formalizados.

Validación: commit 66749836d5e0e52604077b787358ac27c4e5a897.
https://github.com/david-arruga/ATL-LEAN/actions/runs/34599115794
Trabajo 103261832581: lake build correcto (748 tareas).
Las 13 auditorías nuevas #print axioms no incluyen sorryAx ni axiomas
matemáticos heredados. relabelRun_accepting no depende de axiomas;
las otras 12 usan propext, Classical.choice y Quot.sound.
El único ajuste de elaboración explicitó los índices de la raíz antes
de simplificar stateIndex; no se modificaron los enunciados ni hipótesis.

## Constructor ejecutable: primer bloque local (14 de septiembre)

La pasada LaTeX acordada llegó a MAIN_REVISADO.tex v0.25. Se conservaron
las pruebas escritas con aclaraciones sobre las alternativas usadas en Lean.
Future Work se limitó a contexto ilustrativo contrastado. No se certifican
el Python histórico ni sus experimentos, ni cada lema escrito literalmente.

ATLExecutable.lean introduce Node (un constructor con referencias) y Schema
(transiciones simbólicas, incluidos tests literales sin enumerar letras).
emit y acceptingBit son definiciones ejecutables; interpret es la
interpretación matemática Prop-valuada y por eso usa lógica clásica.

- emit_correct: interpretación del esquema = deltaSpec, suponiendo los
  contratos de complemento de coaliciones, negación de referencias y etiqueta
  de la referencia propia. El futuro asignador debe establecerlos.
- acceptingBit_correct: el bit emitido coincide con buchiSpec.
- emit_size_le: cada esquema tiene a lo sumo cinco nodos de expresión.

No se ha construido aún el asignador global ni un ACG ejecutable completo.
Las funciones de complemento y referencia negativa son parámetros; su
implementación y costes deben fijarse. La cota local cuenta registros,
no operaciones RAM. Próximo bloque: referencias por ocurrencias, asignación
de registros y validez de todos los destinos, antes del enlace global de
lenguajes y de la prueba de coste.


Validación: GitHub Actions run 34820150230, commit
d10e3639cae8d53c35483c5222d640283c2088a3, lake build correcto (750 tareas).
emit_size_le y acceptingBit_correct dependen solo de propext;
emit_correct de propext, Classical.choice y Quot.sound.
Sin sorryAx ni axiomas matemáticos adicionales en estas tres pruebas.
Las dos igualdades de ejemplo reducen por rfl. No se afirma O(n) de tiempo
para un compilador completo a partir de este bloque.

## Constructor ejecutable: asignador por ocurrencias

Syntax contiene la entrada normalizada con códigos concretos de coaliciones.
Ref identifica un par y su polaridad; negRef es involutiva y no cambia el
índice. dualNode representa la negación normalizada, con su correspondencia
semántica demostrada bajo el contrato de interpretación de referencias.

Store conserva filas en orden inverso de asignación y un contador next.
pushNode añade una fila mediante cons, sin concatenar ni copiar subárboles.
Las pruebas de validez y longitud son campos borrados durante la ejecución.
build recorre postorden y asigna un par por ocurrencia y otro par auxiliar
por cada G/U. El root devuelto sigue siendo el de la obligación, no el
auxiliar añadido al final. Para G/U negativos, el auxiliar referencia
la polaridad opuesta de la raíz, es decir, la fórmula temporal positiva.

- build_root_in_bounds: raíz dentro del almacén.
- build_all_refs_in_bounds: todas las referencias de hijos almacenadas
  están dentro del almacén.
- build_counter_exact: el contador coincide con la longitud de filas.
- build_count: next final = next inicial + syntaxSize + temporalCount.
- build_linear_states: desde vacío, dos estados por fila dan ≤4*syntaxSize.

Estas garantías proceden de la construcción tipada y los lemas usados
al insertar registros, no de axiomas de validez. Las pruebas por rfl
ejercitan también el auxiliar de G negativo.

Pendiente: interpretación global de los registros, semántica de Syntax,
emisión del autómata completo y correspondencia con formulaAutomaton.
La validez de límites no prueba por sí sola que una referencia tenga la
fórmula pretendida. Tampoco build_count prueba tiempo ni espacio de
ejecución: faltan el modelo de costes, la representación final y su análisis.


Validación de este bloque: run 34821021650, commit
56d744357806f25d0932583f1b15ad110c423d08, lake build correcto (750 tareas).
Se corrigió un identificador eliminado por sustitución en la prueba pushNode.
La auditoría final de los ocho teoremas nuevos no contiene sorryAx ni
axiomas matemáticos adicionales; usa como máximo propext, Classical.choice
y Quot.sound. negRef_involutive no depende de axiomas.

## Constructor ejecutable: interpretación semántica de la inserción

syntaxMeaning interpreta la entrada Syntax en Form. rowMeaning interpreta
las filas desde las más antiguas: una fila nueva se interpreta con los
significados de sus predecesoras. signedLabel y storeLabel interpretan
las dos polaridades de cada referencia. El valor por defecto para índices
ausentes no tiene significado contractual; los lemas exigen límites válidos.
Estas funciones de especificación no forman parte del algoritmo build ni
de su futuro coste de ejecución.

- signedLabel_negRef / storeLabel_negRef: cambiar la polaridad equivale
  exactamente a negate.
- meaning_agrees_below: basta coincidir en las referencias de hijos válidas
  para preservar el significado del nodo.
- pushNode_label_old: insertar una fila conserva todas las etiquetas previas
  dentro de los límites del almacén anterior.
- pushNode_label_root / pushNode_label_dual: el nuevo par representa el nodo
  y su negación, usando las etiquetas del almacén resultante.
- pushNode_emit_correct / pushNode_accepting_correct: transición y bit de
  aceptación de la nueva fila coinciden con deltaSpec y buchiSpec de su
  etiqueta real. El complemento de códigos de coaliciones sigue siendo
  una hipótesis explícita.
- build_root_polarity: la raíz devuelta selecciona siempre la fila almacenada
  (negative=false); esa fila puede representar una fórmula temporal negada.
  Esto justifica la distinción de polaridades necesaria para addAuxiliary.

Todavía falta demostrar que build completo preserva las etiquetas iniciales,
que su raíz denota syntaxMeaning de la entrada y que todas sus filas
(incluidas las auxiliares) satisfacen la correspondencia en el almacén final.
Después vendrán la emisión global, el puente de lenguajes y el modelo de
costes. No se afirma aún tiempo O(n) ni corrección global del nuevo ejecutable.

Validación: commit 9e8d8586be24988bd21a1c8a41f62a764565ea19,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34822168646
Trabajo 103906001423: lake build correcto (750 tareas).
Las siete auditorías añadidas no contienen sorryAx ni axiomas matemáticos
adicionales. signedLabel_negRef usa propext; las otras seis, como máximo
propext, Classical.choice y Quot.sound.

## Constructor ejecutable: corrección de la raíz del recorrido completo

build_label_old demuestra que build conserva el significado de todas las
referencias válidas del almacén inicial, para cualquier entrada Syntax.
build_label_root demuestra que la raíz resultante denota exactamente
syntaxMeaning coal f, también partiendo de un almacén no vacío.
build_label_neg_root obtiene la fórmula negada al invertir esa referencia.

La inducción cubre verdad, literal, conjunción, disyunción, next, globally
y until, con ambos valores de polaridad. En los casos binarios se usa la
preservación al construir el segundo operando para mantener la etiqueta
del primero. addAuxiliary_label_old y addAuxiliary_label_root justifican
que añadir el auxiliar G/U conserva el significado de la raíz temporal.
No se presupone la corrección del recorrido: se deriva de pushNode y de
las hipótesis inductivas para los operandos.

Pendiente: correspondencia de todas las filas en el almacén final y
emisión global del ACG, incluido el significado de los propios registros
auxiliares; enlace del lenguaje aceptado con la especificación existente;
modelo de costes y cota temporal. La corrección de la raíz no sustituye
la prueba de las transiciones de todos los estados ni prueba tiempo O(n).

Validación: commit d57fd4a54cf4a7b652f70198bcbac3b408af62a4,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34823609317
Trabajo 103910539046: lake build correcto (750 tareas).
Las cinco auditorías nuevas dependen solamente de propext, Classical.choice
y Quot.sound; sin sorryAx ni axiomas matemáticos adicionales.
Se ajustó la transparencia de las reescrituras (erw) para reducir refsBelow
en los argumentos de prueba que genera build. Los enunciados, las hipótesis
y el algoritmo no se modificaron para resolver los errores de elaboración.

## Constructor ejecutable: significado y transiciones de las filas finales

RowsWellFormed exige que cada hijo sintáctico apunte a un par anterior a
la fila que lo contiene. Es más fuerte que Store.valid, que solamente
acota las referencias por el tamaño final. build_wellFormed preserva esta
propiedad y build_empty_wellFormed la establece desde el almacén vacío.
Los auxiliares G/U se incluyen mediante addAuxiliary_wellFormed.
Las continuaciones propias de emit no son hijos sintácticos y pueden
referirse al propio estado.

lookupRow consulta la lista inversa de filas. lookupRow_bound y
lookupRow_refsBelow prueban límites y dependencia hacia atrás cuando
la consulta devuelve un registro. lookupRow_meaning demuestra que su
etiqueta coincide con meaning de ese registro usando las etiquetas de
la lista final, no las etiquetas antiguas del momento de inserción.
store_lookup_meaning extiende el resultado a ambas polaridades.

store_emit_correct y store_accepting_correct comparan el esquema y el
bit de aceptación de cualquier fila consultada de un almacén bien formado
con deltaSpec y buchiSpec de su etiqueta real. Cubren también los registros
auxiliares, aunque identificar expresamente sus etiquetas con la clausura
histórica sigue siendo parte del puente de representación pendiente.
El complemento de códigos de coaliciones mantiene su contrato explícito.

Pendiente para el ensamblado: totalizar la consulta sobre índices válidos
(prueba de existencia de la fila), construir el ACG completo, comprobar
destinos de todos los esquemas y transportar las ejecuciones/lenguajes a
la especificación anterior. lookupRow recorre una lista: no se afirma coste
constante para esta consulta ni se usa como prueba de compilación lineal.
Siguen pendientes la representación final y el modelo de costes.

Validación: commit 60d1db7563fe0de066d777f3cf0593ddf3b8260e,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34824371367
Trabajo 103912955112: lake build correcto (750 tareas).
Las ocho auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales; emplean como máximo propext, Classical.choice y Quot.sound.
lookupRow_refsBelow usa solo propext; lookupRow_bound, propext y Quot.sound.

## Constructor ejecutable: programa simbólico con consultas y destinos totales

lookupRow_exists demuestra que todo índice menor que la longitud tiene
registro. baseNode usa Option.getD para ser ejecutable y baseNode_lookup
demuestra que, en índices válidos, devuelve el registro existente: el
valor por defecto no interviene en la interpretación de estados válidos.

schemaBelow comprueba todos los destinos de un esquema, incluidas las
continuaciones propias. emit_below lo deriva de los límites del nodo y
de self, en ambas polaridades. programSchema_below aplica esta garantía
a cada estado del programa compilado.

Program reúne el almacén, la raíz y sus pruebas de validez; compileProgram
lo obtiene de build desde vacío. ProgramState es Fin(next) × Bool.
programNode, programSchema y programAccepting proporcionan la interfaz
total para esos estados finitos. programSchema_correct y
programAccepting_correct conectan esa interfaz con deltaSpec y buchiSpec.
compileProgram_initial conecta el estado inicial con syntaxMeaning.
programSchema_size mantiene la cota de cinco nodos por esquema emitido.

Esto ensambla un programa simbólico; todavía no se ha construido el valor
del tipo ACG con destinos tipados como ProgramState, ni demostrado el
transporte de ejecuciones/lenguajes del nuevo programa. La decodificación
de coaliciones y su complemento siguen sujetos al contrato explícito.
La consulta sigue siendo sobre lista y no se afirma que tenga coste
constante. La representación final y la prueba temporal O(n) siguen
pendientes; las cotas de tamaño no sustituyen ese análisis.

Validación: commit 9d57811c3956420631af20e400b2ca19feb9b862,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34825208069
Trabajo 103915631551: lake build correcto (750 tareas).
Las nueve auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales. Usan como máximo propext, Classical.choice y Quot.sound;
emit_below y programSchema_size usan únicamente propext.

## Constructor ejecutable: conversión al tipo ACG finito

programACG convierte Program en un valor ACG (P → Prop) Agt (ProgramState p).
Los destinos de sus átomos estratégicos son estados de Fin(next) × Bool.
resolveRef resuelve las referencias numéricas; resolveRef_correct demuestra
la vuelta exacta a la referencia original bajo su límite. Junto con
programSchema_below, evita el caso de reserva en todos los destinos emitidos.

evalWith evalúa los esquemas simbólicos sobre una letra matemática. Es
noncomputable porque las letras P → Prop requieren evaluación clásica;
no cambia el carácter ejecutable del asignador ni de los esquemas.
evalWith_map y evalWith_agrees_below justifican cambiar sus etiquetas.

- programACG_transition: mapear la transición real por programLabel da
  exactamente deltaSpec de la fórmula etiquetada.
- programACG_buchi: el conjunto de aceptación coincide con buchiSpec.
- programACG_initial: desde compileProgram, la raíz etiqueta syntaxMeaning.
- programACG_finite: el tipo de estados del nuevo ACG es finito.

Sigue pendiente el transporte de ejecuciones/lenguajes en ambos sentidos
para este nuevo constructor por ocurrencias, incluida la relación de sus
etiquetas con la clausura declarativa. No debe identificarse automáticamente
con el constructor matemático anterior, que empleaba representantes canónicos.
El contrato de complemento de coaliciones sigue explícito. Tampoco este
bloque prueba tiempo O(n): la representación de salida y el modelo de costes
continúan pendientes.

Validación: commit 518e2613d556c618eddeecba7f313ce7f4480433,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34826443886
Trabajo 103919599437: lake build correcto (750 tareas).
Las siete auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales. Usan como máximo propext, Classical.choice y Quot.sound;
resolveRef_correct usa solo propext.

## Constructor ejecutable: proyección efectiva de ejecuciones a fórmulas

ruleACG presenta deltaSpec y buchiSpec sobre el tipo completo Form.
Es un destino intermedio de transporte: no se afirma que su tipo de estados
sea finito ni que su corrección semántica global esté ya demostrada.
Su q0 convencional no interviene en estos teoremas: se usa siempre
AcceptsCGSByRunFrom con la fórmula inicial indicada explícitamente.

program_run_projects aplica accepts_map a programLabel usando las
correspondencias de transiciones y Büchi demostradas. No requiere
inyectividad de etiquetas: distintas ocurrencias pueden representar
la misma fórmula. Tampoco requiere finitud del estado CGS.

compiled_run_projects fija el inicio de la ejecución proyectada en
syntaxMeaning de la entrada. program_run_witness_projects muestra el
testigo concreto relabelRun: preserva validez y aceptación del árbol,
incluidas todas sus ramas infinitas. No sustituye el transporte por una
comparación indirecta con satisfacción ATL.

Esta es una proyección en un sentido hacia la presentación no restringida
de las reglas. Pendiente inmediato: relacionar todas las etiquetas del
programa con la clausura declarativa de la entrada, conectar con el
formulaAutomaton finito ya certificado y construir el transporte inverso.
No se da todavía por cerrada soundness/completeness del nuevo constructor
ejecutable. La cota temporal O(n) también permanece pendiente.

Validación: commit 84110b8106f444112c44049963d0836f2d37290c,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34827748425
Trabajo 103923690250: lake build correcto (750 tareas).
Las tres auditorías nuevas usan propext, Classical.choice y Quot.sound,
sin sorryAx ni axiomas matemáticos adicionales.

## Constructor ejecutable: clausura finita y transporte inverso

LabelsIn y build_labelsIn demuestran que el asignador conserva cualquier
familia de fórmulas que cumpla ClosureRules y contenga la entrada.
La prueba cubre los dos signos y los auxiliares next de G/U.
compiled_label_in_closure aplica la minimalidad declarativa: toda etiqueta
del programa pertenece a DeclarativeClosure de syntaxMeaning de la entrada.
No se presupone esta pertenencia ni se postula un nuevo lema de clausura.

compiledProjection convierte los estados por ocurrencias en FormulaState.
compiledProjection_transition conserva exactamente las transiciones.
compiled_run_to_closure transporta ejecuciones aceptantes al
formulaAutomaton finito ya certificado; compiled_run_sound obtiene
soundness del nuevo constructor, bajo Finite Agt.

El inverso no usa un representante global por fórmula. OccurrenceLift.Node
conserva una ocurrencia y el nodo correspondiente de la ejecución original.
family_exists usa transition_finite_labels para seleccionar finitos hijos
que cubran la transición real y mantengan esa correspondencia.
accepts_lift despliega esas familias con FiniteUnfold; cada rama nueva
proyecta una rama de la ejecución original y la reflexión de Büchi
preserva aceptación. No se exige inyectividad ni sobreyectividad global
del mapa, ni finitud de los estados del CGS; sí Finite Agt para este
levantamiento por soporte finito. La raíz a levantar tiene preimagen dada.

closure_run_to_compiled especializa ese levantamiento a compiledProjection.
compiled_closure_run_iff demuestra la equivalencia de ejecuciones aceptantes,
desde cualquier estado del programa y cualquier estado CGS.
compiled_run_correct combina esa equivalencia con formulaAutomaton_correct:
aceptación por ejecuciones desde la raíz nueva ↔ Holds de syntaxMeaning.

Alcance: entrada Syntax normalizada y códigos de coalición cuyo flip
decodifica como complemento. Se cierra así la corrección semántica por
ejecuciones del nuevo constructor desde esa interfaz. Sigue pendiente
concretar la conexión de la entrada ATL general con los códigos de esa
interfaz y su coste; también el modelo de costes y la cota temporal O(n).
La pertenencia de las etiquetas a la clausura está demostrada; no se
presenta como una prueba de igualdad de conjuntos/sobreyectividad de todas
las etiquetas. Esa igualdad no fue necesaria para el transporte desde la
raíz dada. El teorema nuevo usa aceptación por ejecuciones; no se ha añadido
aquí un corolario explícito para AcceptsCGS posicional del nuevo constructor.

Las construcciones de levantamiento son pruebas matemáticas clásicas:
no se incluyen en el algoritmo ni en el futuro coste de compilación.

Validación final: commit d3307c9aa5f94a218b7ed4681c9c11fd87b35009,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34829746344
Trabajo 103930012983: lake build correcto (750 tareas).
Las diez auditorías nuevas, incluida compiled_run_correct, usan solo
propext, Classical.choice y Quot.sound. Sin sorryAx ni axiomas matemáticos
adicionales. Se corrigieron pasos de elaboración de proyecciones/etiquetas
y una táctica rfl redundante; no se debilitaron los enunciados ni se añadieron
hipótesis para cerrar las pruebas.

## Constructor ejecutable: entrada ATL general, coaliciones y aceptación posicional

Input representa toda la gramática ATL original, incluidas negaciones
arbitrarias, con códigos de coalición como datos. normalizeInput es una
recursión ejecutable por polaridad que produce Syntax.
normalizeInput_meaning demuestra igualdad exacta con normalize de
ATLCompilation; no se postula una nueva equivalencia semántica.
normalizeInput_size acota el tamaño normalizado por inputNodeCount.

compileInput une ese frente de entrada con compileProgram.
input_run_correct conecta aceptación por ejecuciones con models de
inputMeaning para cualquier decodificador cuyo flip sea complemento.
compileInput_linear_states da ≤4*inputNodeCount, incluidos los auxiliares.

CoalitionCode Agt = Agt → Bool, decodeCoal y flipCoal concretan la
pertenencia booleana. flipCoal_correct descarga el contrato de complemento.
Con Finite Agt, el tipo de códigos también es finito. Esto todavía no es
una representación empaquetada ni una afirmación de coste constante.

encodeInput permite relacionar cualquier ATLForm con Input. encodeCoal
utiliza decide clásico sobre Prop, y encodeCoal_correct prueba su
representabilidad exacta. Este puente lógico es noncomputable: no se
presenta como un procedimiento efectivo para decidir coaliciones Prop
arbitrarias. Las entradas ejecutables suministran directamente sus códigos
de pertenencia booleanos; normalizeInput y compileInput siguen siendo def.

boolean_input_run_correct y atl_encoded_run_correct cierran la aceptación
por ejecuciones desde la entrada general. boolean_input_accepts_iff y
atl_encoded_accepts_iff usan la equivalencia posicional/ejecución ya
demostrada y la finitud de ProgramState para cerrar también AcceptsCGS.
Sus hipótesis son Finite Agt; no requieren estados CGS finitos.
atl_encoded_linear_states mide la cota de estados sobre inputSize de
la ATLForm original, contando cada constructor como en la especificación.

Se cierra la conexión semántica de entrada ATL general, normalización,
asignador, ACG y aceptación posicional. Pendiente: representación final
eficiente de la salida y códigos bajo un modelo concreto de costes;
formalización del tiempo y espacio de compilación. No se afirma O(n)
de tiempo por haber demostrado tamaño lineal o representación matemática.

Validación: commit f48d942e1d328d9ef1f377998723767be91cfc71,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34830662772
Trabajo 103932974664: lake build correcto (750 tareas).
Las trece auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales; usan como máximo propext, Classical.choice y Quot.sound.

## Constructor ejecutable: emisión completa sin consultas repetidas

Entry materializa un estado firmado, su esquema y su bit de aceptación.
emitRows recorre una vez la lista inversa de registros, recupera el
identificador con el contador next y emite ambas polaridades mediante cons.
No llama a lookupRow/baseNode, no concatena listas, no calcula su longitud
durante la emisión y no enumera letras del alfabeto.
programTable aplica ese recorrido al almacén del programa.

emitRows_contains y emitRows_members establecen la correspondencia en ambos
sentidos entre registros originales y entradas emitidas.
programTable_record_correct garantiza, para cada ProgramState, una entrada
cuyo esquema y aceptación son exactamente programSchema/programAccepting.
programTable_all_correct prueba para toda entrada sus límites, destinos,
interpretación deltaSpec y condición buchiSpec; no hay entradas fuera de
esas garantías.

emitRows_length y programTable_length dan dos entradas por par.
emitRows_schemaSize acota a diez nodos de esquema por par.
compileInput_table_size da, sobre la entrada general:
longitud de tabla ≤4*inputNodeCount y tamaño agregado de esquemas
≤20*inputNodeCount. Son medidas de registros/nodos, no de bytes del
contenido de proposiciones o coaliciones ni de pasos de máquina.

Este bloque aporta un algoritmo concreto de emisión completa compatible
con la semántica verificada y evita generar la salida mediante consultas
repetidas en la lista. Sigue pendiente instrumentar y justificar un modelo
de costes para normalización, asignación y emisión, y fijar sus supuestos
de representación. Todavía no se presenta un teorema temporal O(n).

Validación: commit 5adcf333d167b97e545a0704cb91b84d5fe29f52,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34831814598
Trabajo 103936649105: lake build correcto (750 tareas).
Las ocho auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales; usan como máximo propext, Classical.choice y Quot.sound.

## Coste instrumentado de las tres fases

Se fija un modelo abstracto de operaciones acotadas sobre registros:
una unidad por visita a un constructor de entrada/sintaxis, otra por
asignación de par, una por inspección de constructor de lista de salida
(incluido nil) y una por emisión de entrada firmada de tamaño acotado.
flipWork añade el coste flipCost de los complementos efectivamente usados.
La configuración/registro final añade una unidad. Los símbolos y códigos
se manejan mediante referencias; la aritmética de índices es de palabras.
Las operaciones locales compuestas se tratan como operaciones de coste
acotado, no como instrucciones individuales del procesador.

normalizeTimed_value, buildTimed_value y emitTimed_value demuestran que
quitar los contadores devuelve exactamente normalizeInput, build y
emitRows. compileTimed calcula cada fase una sola vez y comparte su
resultado. compileTimed_value identifica su salida (raíz y tabla) con
compileInput/programTable ya verificados.

Recuentos comprobados:
- normalizeTimed_cost = inputNodeCount.
- buildTimed_cost = 2*syntaxSize + temporalCount
  (visita + par ordinario, y un par adicional por G/U).
- emitTimed_cost_le ≤ (3+2*k)*numeroDePares + 1,
  si flipCost A ≤ k para todo código A.
- compileTimed_linear ≤ (12+4*k)*inputNodeCount para toda entrada Input.

Para k fijo e independiente de la fórmula, la última desigualdad establece
coste O(n) EN ESTE MODELO. La constante se absorbe porque toda entrada
tiene al menos un constructor. Los recuentos incluyen normalización,
asignación y emisión, no solo tamaño de salida.

Alcance importante: es una prueba formal del coste abstracto instrumentado,
con igualdad funcional de la salida. No es una certificación del backend
de Lean ni de tiempos reales, ni una prueba de refinamiento a un intérprete
RAM/instrucciones máquina. La interpretación como tiempo RAM requiere los
supuestos indicados de operaciones acotadas, índices de palabra y códigos
con complemento de coste acotado (por ejemplo, al fijar agentes y una
representación apropiada). El codificador clásico desde coaliciones Prop
no está incluido; la entrada efectiva suministra códigos directamente.
La contabilidad instrumentada y las pruebas no se cuentan como trabajo
del algoritmo sin instrumentación.

Esta etapa cierra la cota temporal abstracta del constructor instrumentado.
No acredita por sí sola un coste en bits con códigos/símbolos arbitrarios,
el uso máximo de memoria real o una implementación concreta empaquetada.
El LaTeX debe reflejar el modelo y este alcance al describir qué parte
del coste está comprobada en Lean.

Validación final: commit 230c71f69723dad82547f75939ba574e88cec897,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34833436905
Trabajo 103941809858: lake build correcto (750 tareas).
Las ocho auditorías nuevas no contienen sorryAx ni axiomas matemáticos
adicionales; usan como máximo propext, Classical.choice y Quot.sound.
Se explicitaron las igualdades de almacenes intermedios y la combinación
aritmética; no se debilitó el enunciado ni el vínculo con la salida.


## Solver finito — primer bloque: atractor ejecutable

Añadido BuchiSolver.lean y registrado como objetivo de lake build.
FiniteArena n representa vértices Fin n, propietarios booleanos y sucesores
finitos no vacíos, con conversión a Arena en Games.lean. pre restringe todos
los sucesores a K. La definición admite también subconjuntos no totales;
para interpretarlos como juegos inducidos será necesario justificar SubArena.

close calcula un punto fijo por ampliaciones de Finset y devuelve una
certificación de inclusión, cierre y minimalidad. remaining_decreases prueba
la disminución estricta de K.card - X.card cuando la ampliación cambia X;
Lean acepta la recursión como terminante. attractor_correct demuestra, para
U incluido en K, que el resultado contiene U, está incluido en K, es fijo
por X ↦ X ∪ pre(X) y está incluido en todo otro conjunto fijo que contiene U.
step_eq_iff identifica ese cierre con pre(X) incluido en X. Para U no incluido
en K, la función usa U ∩ K explícitamente.

Es un algoritmo de referencia por puntos fijos, NO la implementación con cola
ni una prueba de coste lineal. No calcula todavía las regiones Büchi.
Pendiente: rangos/estrategias de alcance y propiedad de evitación, eliminación
sobre subarenas, corrección de regiones, refinamiento a cola y contadores,
arena finita del ACG y composición completa con el compilador.

Validación: commit 63c3256fd0f4e19926de707a73e999e73223a710,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34957975342
Trabajo 104344475501: lake build correcto (752 tareas).
Las auditorías de attractor_correct y remaining_decreases solo muestran
propext, Classical.choice y Quot.sound; no sorryAx ni axiomas nuevos.
Se corrigió una importación demasiado amplia que colisionaba con Path de ATL;
no se modificaron los enunciados para eludir la comprobación.

## Solver finito — complemento y evitación del atractor

TotalOn expresa totalidad en la subarena actual y totalOn_iff_subArena
la conecta con SubArena de Games.lean. La totalidad global no se sustituye
por una suposición injustificada de totalidad de cualquier subconjunto.

outside_owner_successor: fuera del atractor del jugador i, todos sus
sucesores internos siguen fuera. outside_opponent_successor: en una
posición del adversario fuera del atractor existe un sucesor interno fuera.
complement_total: K menos el atractor es una subarena total si K lo era.

avoidance_policy construye una política posicional uniforme, legal dentro
de K, que elige fuera del atractor en las posiciones del adversario que
están fuera. avoidance_forever prueba que TODA partida legal que permanece
en K, empieza fuera y respeta esas elecciones evita el atractor y U para
siempre. El otro jugador solo está restringido por legalidad en K. No se
afirma que este argumento prohíba salidas de K en el juego original; esas
salidas requieren los invariantes de capas eliminadas del solver.

Validación: commit 25e75e150aa1594359ebe0801ebb67e1fca1d6d2,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34959331625
Trabajo 104348901387: lake build correcto (752 tareas).
complement_total y avoidance_forever usan solo propext, Classical.choice
y Quot.sound; sin sorryAx ni axiomas matemáticos adicionales.
No se modifican el constructor ATL, Python ni LaTeX.

Siguiente obligación: progreso/rangos dentro del atractor para alcanzar U,
después eliminación Büchi y corrección de las regiones calculadas. La
política probada aquí es un testigo matemático de existencia; no se presenta
todavía como una rutina ejecutable de extracción de estrategias.


## Solver finito — rangos y alcance del objetivo

stage define las aproximaciones finitas del atractor desde U ∩ K.
mem_attractor_iff_stage prueba que pertenecer al atractor ejecutable equivale
a entrar en alguna de esas etapas. entryRank es la primera etapa de entrada;
fuera del atractor su valor por defecto no tiene significado de distancia.

ranked_predecessor identifica la etapa precedente de todo vértice del
atractor que todavía no está en U. reachability_policy obtiene una única
política posicional legal en K: en posiciones del jugador atraído elige un
sucesor de rango estrictamente menor; en posiciones del adversario TODOS
los sucesores internos tienen rango menor, mientras no se haya alcanzado U.

reaches_target demuestra que toda partida legal que permanece en K,
comienza en el atractor y respeta esa política alcanza U en un tiempo
t ≤ entryRank del vértice inicial. No exige cooperación del adversario.
Junto con avoidance_forever, se tienen las dos direcciones operacionales
del atractor relativo a una subarena total.

entryRank y las políticas son herramientas matemáticas no computables
por elección clásica; no se presenta un extractor ejecutable de estrategias
ni una cota de tiempo del algoritmo de atractor. Llegar una vez a U tampoco
demuestra por sí solo la condición Büchi de visitas infinitas. Pendientes:
eliminación Büchi y corrección de sus regiones, refinamiento eficiente,
arena finita del ACG y composición con el compilador.

Validación: commit b90ba613b918b0e603d8659a6db0fff12626951c,
https://github.com/david-arruga/ATL-LEAN/actions/runs/34961022032
Trabajo 104354362776: lake build correcto (752 tareas).
mem_attractor_iff_stage, reachability_policy y reaches_target dependen solo
de propext, Classical.choice y Quot.sound; sin sorryAx ni axiomas nuevos.
Se corrigió una igualdad tras separar casos del rango, sin modificar
enunciados ni hipótesis. No se modifican ATL, Python ni LaTeX.
