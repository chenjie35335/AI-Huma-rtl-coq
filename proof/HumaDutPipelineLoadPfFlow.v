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
Module PipelineLoadPfFlow.
Import PipelineLoadPfCheck PipelineLoadPfFlags WbRob Select.
Local Notation net := (row_at cells).
Definition pair z := (StqWrite.cut z 2 1=?1,StqWrite.cut z 1 1=?1).
Definition bits2 st x := (flag st (id (b x)),flag st (id (c x))).
Definition pf st src:=match src with
 | Start q=>bits2 st (flags q)
 | Next l=>pair (word st (id l)) end.
Lemma bits x u v w z : 0<=v<2^1 -> 0<=w<2^1 ->
 pair (parts x (parts (parts u v 1 1) (parts w z 1 1) 2 2) 3 4)=(v=?1,w=?1).
Proof.
 intros V W. unfold pair. repeat (rewrite StqWrite.cut_split by lia;cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 rewrite !StqWrite.cut_zero by lia. rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ W). reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma pack x y : atwidth x 3 -> four net y ->
 exists q, G 7 (union x y) q /\ pair q=bits2 st y.
Proof.
 intros X (A & B & C & D).
 pose proof (LoadAddress.combine d st 1 1 (op (a y)) (op (b y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ A) (PhysicalPc.get d st H _ _ _ _ B)) as U.
 pose proof (LoadAddress.combine d st 1 1 (op (c y)) (op (e y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ C) (PhysicalPc.get d st H _ _ _ _ D)) as V.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) U V) as W.
 eexists. split; [exact (LoadAddress.combine d st 3 4 (op x) _ _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ X) W)|].
 apply bits;[exact (proj1 (PhysicalPc.get d st H _ _ _ _ B))|exact (proj1 (PhysicalPc.get d st H _ _ _ _ C))].
Qed.
Lemma prev src : WbRobStep.ready src ->
 ev d st (marker src true)=value 1 (Z.b2z (fst(pf st src))) /\
 ev d st (marker src false)=value 1 (Z.b2z (snd(pf st src))) /\
 exists q, G 7 (whole src) q /\ pair q=pf st src.
Proof.
 destruct src as [q|l].
 - intros [T F]. destruct F as (A&B&C&D). split;[exact (tap_bit d st H _ _ _ B)|].
   split;[exact (tap_bit d st H _ _ _ C)|exact (pack _ _ T (conj A (conj B (conj C D))))].
 - intro T. split;[exact (RobFlags.bit_at d st H (t l 7 2) ltac:(split;[exact T|cbn;lia]))|].
   split;[exact (RobFlags.bit_at d st H (t l 7 1) ltac:(split;[exact T|cbn;lia]))|].
   exists (word st (id l)). split; [exact (PhysicalPc.get _ _ H _ _ _ _ T)|reflexivity].
Qed.
Hypothesis Routed:routed d st.
Lemma step src s k p i j v : WbRobStep.ready src -> atwidth (cleared s) 3 -> four net (updated s) ->
 located p i k 1 ->
 drives (out s) 7 (VExprCond (node k) (union (cleared s) (updated s)) (whole src)) ->
 check net (row_at inputs) j src k s v=true ->
 pf st (Next (out s))=(false,false) ->
 pf st src=(false,false) /\ (flag st k=true -> fault st j=false).
Proof.
 intros R X F T D U Safe.
 destruct (prev _ R) as [L [P [x [A B]]]]. destruct (pack _ _ X F) as [y [C E]].
 pose proof (tap_bit _ _ H _ _ _ T) as Sel.
 destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ D ltac:(lia) Sel C A) as [_ V].
 change (rd d st (id (out s)) = value 7 (if flag st k then y else x)) in V.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in V.
 change (pair (word st (id (out s)))=(false,false)) in Safe.
 unfold word in Safe. rewrite V in Safe. destruct (flag st k) eqn:Z.
 - change (pair y=(false,false)) in Safe. rewrite E in Safe.
   unfold bits2 in Safe. injection Safe as S1 S2.
   destruct (protect _ _ H _ _ _ _ _ _ _ U Routed Sel L P S1 S2) as (L0&P0&F0).
   split;[rewrite (surjective_pairing (pf st src)),L0,P0;reflexivity|auto].
 - change (pair x=(false,false)) in Safe. rewrite B in Safe. split;[exact Safe|discriminate].
Qed.
End Circuit.
End PipelineLoadPfFlow.
