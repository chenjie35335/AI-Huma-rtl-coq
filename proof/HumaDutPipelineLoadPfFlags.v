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
Module PipelineLoadPfFlags.
Import PipelineLoadPfCheck NpcDeepLdEval.
Definition fault st (k:nat):= match k with
 |6%nat=> flag st 282593|7%nat=>flag st 282566|8%nat=>flag st 282539|9%nat=>flag st 282515|_=>false end.
Local Notation net:=(row_at cells).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation "'seen' e x" := (ev d st e=value 1 (Z.b2z x)) (at level 10, e at level 9,x at level 9).
Lemma chan k:seen (added k) (fault st k) /\ (exists x,seen (other k) x) /\ exists y,seen (clear k) y.
Proof.
 assert (B:k=6%nat \/ k=7%nat \/ k=8%nat \/ k=9%nat \/ k=10%nat \/ k=11%nat \/ k=12%nat \/ (k<6 \/ 12<k)%nat) by lia.
 destruct B as [->|[->|[->|[->|[->|[->|[->|R]]]]]]].
 - split;[exact (tap_bit d st H 282593 502%nat 553%nat ltac:(vm_compute;split;reflexivity))|].
   split;[eexists;exact (tap_bit d st H 282592 440%nat 570%nat ltac:(vm_compute;split;reflexivity))|exists false;reflexivity].
 - split;[exact (tap_bit d st H 282566 502%nat 538%nat ltac:(vm_compute;split;reflexivity))|].
   split;[eexists;exact (tap_bit d st H 282565 440%nat 566%nat ltac:(vm_compute;split;reflexivity))|exists false;reflexivity].
 - split;[exact (tap_bit d st H 282539 502%nat 523%nat ltac:(vm_compute;split;reflexivity))|].
   split;[eexists;exact (tap_bit d st H 282538 440%nat 562%nat ltac:(vm_compute;split;reflexivity))|exists false;reflexivity].
 - split;[exact (tap_bit d st H 282515 502%nat 508%nat ltac:(vm_compute;split;reflexivity))|].
   split;[eexists;exact (tap_bit d st H 282514 440%nat 558%nat ltac:(vm_compute;split;reflexivity))|exists false;reflexivity].
 - split;[reflexivity|]. split.
   + eexists. exact (RobFlags.bit_at d st H (ReadZero.t (L 95800 417 187) 166 162) ltac:(vm_compute;repeat constructor;discriminate)).
   + eexists. exact (tap_bit d st H 57574 418%nat 806%nat ltac:(vm_compute;split;reflexivity)).
 - split;[reflexivity|]. split.
   + eexists. exact (RobFlags.bit_at d st H (ReadZero.t (L 95806 451 192) 166 162) ltac:(vm_compute;repeat constructor;discriminate)).
   + eexists. exact (tap_bit d st H 57586 451%nat 791%nat ltac:(vm_compute;split;reflexivity)).
 - split;[reflexivity|]. split.
   + eexists. exact (RobFlags.bit_at d st H (ReadZero.t (L 95812 473 311) 166 162) ltac:(vm_compute;repeat constructor;discriminate)).
   + eexists. exact (tap_bit d st H 57597 475%nat 152%nat ltac:(vm_compute;split;reflexivity)).
 - do 13 (destruct k;[first [solve [lia]|split;[reflexivity|split;exists false;reflexivity]]|]).
   split;[reflexivity|split;exists false;reflexivity].
Qed.
Lemma add x a b l r:drives x 1 (VExprBinOp VBinBOr l r) -> seen l a -> seen r b ->
 PhysicalGuard.read d st (id x) (a||b).
Proof.
 intros D A B. apply (compute d st H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in A,B. rewrite A,B. destruct a,b;reflexivity.
Qed.
Lemma protect k src g s xs x y:
 check net (row_at inputs) k src g s xs=true -> routed d st ->
 PhysicalGuard.read d st g true -> seen (marker src true) x -> seen (marker src false) y ->
 flag st (id (b (updated s)))=false -> flag st (id (c (updated s)))=false ->
 x=false /\ y=false /\ fault st k=false.
Proof.
 destruct xs as [[[m p] r] h]. unfold check. rewrite !andb_true_iff.
 intros [[[[[M C] P] R] B] Y] Run Sel HX HY X0 Y0.
 apply drives_ok in M,C,P,R,B.
 destruct (chan k) as [D [[w W] [t T]]].
 pose proof (add _ _ _ _ _ M HX D) as E.
 pose proof (add _ _ _ _ _ C HY W) as F.
 rewrite (ReadRoute.bit_value _ _ _ _ F) in Y0. rewrite Y0 in F.
 pose proof (logical d st H _ _ _ _ _ P T F) as G. rewrite andb_false_r in G.
 assert (Z:PhysicalGuard.read d st (id (cell r)) (x || fault st k)).
 { apply (compute d st H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in G. unfold PhysicalGuard.read in E. rewrite G,E. destruct (x||fault st k);reflexivity. }
 assert (I:input_at (id (cell h)) (ReadZero.page (cell h)) (idx (cell h))).
 { unfold input_at. destruct (row_at inputs _ _) as [[j u a [v|] z]|];try discriminate. now apply Z.eqb_eq. }
 pose proof (Run _ _ _ I) as Ex.
 pose proof (Select.mux_value d st H _ _ _ _ _ _ _ (Z.b2z (x||fault st k)) B ltac:(lia)
   ltac:(destruct (x||fault st k);cbn;lia) Sel Z Ex) as Good.
 rewrite (ReadRoute.bit_value _ _ _ (x||fault st k) Good) in X0.
 rewrite orb_false_iff in X0,Y0. tauto.
Qed.
End Run.
End PipelineLoadPfFlags.
