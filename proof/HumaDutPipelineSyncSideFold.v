From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutResultCheck HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutWbRobLanes.
From Huma Require Import HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfBank0 HumaDutPipelineLoadPfBank1 HumaDutPipelineLoadPfBank2 HumaDutPipelineLoadPfBank3.
From Huma Require Import HumaDutReadRoute HumaDutRobFlags HumaDutWbRobStep HumaDutLoadAddress HumaDutExLoadResponse HumaDutPipelineLoadPfRows.
From Huma Require Import HumaDutPipelineLoadPfFlags.
From Huma Require Import HumaDutPipelineLoadPfFlow.
From Huma Require Import HumaDutPipelineLoadPfFold.
Module PipelineSyncSideFold.
Import PipelineLoadPfCheck PipelineLoadPfFlags PipelineLoadPfFlow WbRob NpcDeepLdEval Select.
Local Notation net := (row_at cells).
Local Notation ext := (row_at inputs).
From Huma Require Import HumaDutPipelineSyncPfFold.
Import PipelineSyncPfFold.
Section Side.
Variable ld:bool.
Definition absent (p:bool*bool):=(if ld then fst p else snd p)=false.
Definition safe st k:=absent (fault st k,store st k).
Definition quiet st us:=forall u,In u us -> flag st (id(change_en u))=true -> safe st (tag u).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis R:routed d st.
Local Notation "'seen' e x" := (ev d st e=value 1 (Z.b2z x)) (at level 10, e at level 9,x at level 9).
Lemma forward k src g s xs x y:
 check net ext k src g s xs=true -> PhysicalGuard.read d st g true ->
 seen (marker src true) x -> seen (marker src false) y -> absent (x,y) -> safe st k ->
 absent (bits2 st (updated s)).
Proof.
 destruct xs as [[[m p] r] h]. unfold check. rewrite !andb_true_iff.
 intros [[[[[M C] P] D] B] Y] Sel HX HY Clean Safe.
 apply drives_ok in M,C,P,D,B.
 destruct (chan _ _ H k) as [U [_ [t T]]]. pose proof (channel _ _ H k) as W.

 pose proof (PipelineLoadPfFlags.add _ _ H _ _ _ _ _ M HX U) as E.
 pose proof (PipelineLoadPfFlags.add _ _ H _ _ _ _ _ C HY W) as F.
 pose proof (logical d st H _ _ _ _ _ P T F) as G.
 unfold bits2. rewrite (ReadRoute.bit_value _ _ _ _ F).
 unfold safe,absent in *. destruct ld;[|cbn in Clean,Safe |- *; now rewrite Clean,Safe].
 change (x=false) in Clean. change (fault st k=false) in Safe.
 rewrite Clean,Safe in E.
 assert (Z:PhysicalGuard.read d st (id (cell r)) false).
 { apply (compute d st H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in G. unfold PhysicalGuard.read in E. rewrite G,E. destruct (t && (y || store st k));reflexivity. }
 assert (J:input_at (id (cell h)) (ReadZero.page (cell h)) (idx (cell h))).
 { unfold input_at. destruct (row_at inputs _ _) as [[j u a [v|] z]|];try discriminate. now apply Z.eqb_eq. }
 pose proof (Select.mux_value d st H _ _ _ _ _ _ _ (Z.b2z false) B ltac:(lia) ltac:(cbn;lia) Sel Z (R _ _ _ J)) as Good.
 rewrite (ReadRoute.bit_value _ _ _ false Good). reflexivity.
Qed.
Lemma step src s k p i j v : WbRobStep.ready src -> atwidth (cleared s) 3 -> four net (updated s) ->
 located p i k 1 ->
 drives (out s) 7 (VExprCond (node k) (union (cleared s) (updated s)) (whole src)) ->
 check net ext j src k s v=true ->
 absent (pf st src) -> (flag st k=true -> safe st j) -> absent (pf st (Next (out s))).
Proof.
 intros A0 X F T D U Clean No.
 destruct (prev _ _ H _ A0) as [L [P [x [A B]]]]. destruct (pack _ _ H _ _ X F) as [y [C E]].
 pose proof (tap_bit _ _ H _ _ _ T) as Sel.
 destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ D ltac:(lia) Sel C A) as [_ V].
 change (rd d st (id (out s)) = value 7 (if flag st k then y else x)) in V.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in V.
 change (absent (pair (word st (id (out s))))).
 unfold word. rewrite V. destruct (flag st k) eqn:Z.
 - change (absent (pair y)). rewrite E. refine (forward _ _ _ _ _ _ _ U Sel L P _ (No eq_refl)). now rewrite <-surjective_pairing.
 - change (absent (pair x)). now rewrite B.
Qed.
Lemma prefix k src ws ss n ts xs :
 (n<128)%nat -> WbRobStep.ready src -> chain net n k src ws ss -> incl ws winners ->
 front net ext n src ws ss ts xs=true -> absent (pf st src) ->
 let z:=WbRobPending.final_node src ss in
 (exists ys, PipelineLoadPfCheck.tail net ext z ts ys=true) /\ absent (pf st z).
Proof.
 revert k src ss xs. induction ws as [|w ws IH];intros k src [|s ss] xs N A C W F P;
 try contradiction;[split;[exists xs;exact F|exact P]|].
 destruct xs as [|x xs];[discriminate|].
 destruct C as [(M & G & D) C]. apply andb_true_iff in F as [U K].
 exact (IH (S k) (Next(out s)) ss xs N (width_of _ _ _ D) C (fun x I=>W x (or_intror I)) K
  (step _ _ _ _ _ _ _ A (width_of _ _ _ M) G
   (WbRobStep.selector_width _ _ (W _ (or_introl eq_refl)) N) D U P (fun _=>ltac:(unfold safe,absent;destruct ld;reflexivity)))).
Qed.
Lemma tail_path l us z xs: later net l us z -> atwidth l 7 ->
 PipelineLoadPfCheck.tail net ext (Next l) us xs=true ->
 absent (pf st (Next l)) -> quiet st us -> absent (pair (word st (id z))).
Proof.
 revert l xs. induction us as [|u us IH].
 - intros l xs -> _ _ E _. exact E.
 - intros l [|x xs] [(T&_&M&F&D) C] A B P Q;[discriminate|]. apply andb_true_iff in B as [U V].
   exact (IH _ _ C (width_of _ _ _ D) V
      (step (Next l) (port u) _ _ _ _ _ A (width_of _ _ _ M) F T D U P (Q _ (or_introl eq_refl)))
      (fun u I=>Q u (or_intror I))).
Qed.
Definition clean st n:=absent (flag st (SqNextEntries.start (n mod 8) (n/8)+21),flag st (SqNextEntries.start (n mod 8) (n/8)+22)).
Theorem retained n:(n<128)%nat -> let t:=WbRobEdge.entry n in
 clean st n -> quiet st (suffix t) -> absent (pair (word st (id (last7 t)))).
Proof.
 intros N t Clean Q. destruct (WbRobPending.physical _ N) as [[_ [A B]] C].
 destruct (PipelineLoadPfRows.physical _ N) as [xs V].
 unfold test in V. apply andb_true_iff in V as [J V]. rewrite andb_true_iff,!Z.eqb_eq in J. destruct J as [X Y].
 assert (W:incl (rev winners) winners) by (intros w I;now apply in_rev).
 unfold clean in Clean. rewrite <-X,<-Y in Clean.
 destruct (prefix O (Start (init (WbRobPending.entry n))) _ _ _ _ _ N (conj A B) C W V Clean) as [[ys U] K].
 destruct (WbRobEdge.physical _ N) as [E [G [T _]]].
 unfold WbRobPending.endpoint in E. rewrite E in U,K.
 exact (tail_path _ _ _ _ T G U K Q).
Qed.
End Run.
End Side.
End PipelineSyncSideFold.

