From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutArbKill HumaDutExLoadBits HumaDutStqFastTypeQBClear.
Module NpcDeepLdCut.
Import ReadZero NpcDeepLdGate NpcDeepLdCutPins.
Local Opaque route NpcDeepLdGate.route LdOwnerPins.route.
Definition bits st q:=word st (id (dep (route q))).
Definition packet st q:=StqWrite.grab st (LdOwnerPins.payload (LdOwnerPins.route q)) 7 32.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma disj4 l m:atwidth l 4 -> drives m 1 (red l) ->
 flag st (id m)=negb (word st (id l)=?0).
Proof.
 intros W D. destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [B V].
 apply (ReadRoute.bit_value d). apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,red,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (word st (id l) mod 2^4 =? 0))))) =
    value 1 (Z.b2z (negb (word st (id l) =? 0)))).
 rewrite (Z.mod_small _ _ B). destruct (word st (id l)=?0);reflexivity.
Qed.
Lemma blocked l a b m x y:atwidth l 32 -> atwidth a 1 ->
 drives b 1 (active a) -> drives m 32 (hit l) -> drives x 1 (red m) ->
 drives y 1 (la (op b) (op x)) ->
 flag st (id y)=flag st 236994 && flag st (id a) && negb (Z.land (word st (id l)) (word st 165934)=?0).
Proof.
 intros L A B M X Y.
 pose proof (ArbKill.conflict _ _ H (Tap (id l) 32 None (ReadZero.page l) (idx l)) _ _ (conj L eq_refl) M X) as U.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ Y
  (CsrIrq.land _ _ H _ _ _ _ _ _ _ B (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))
    (tap_bit _ _ H _ _ _ A)) U)).
Qed.
Lemma choose_value q l x : 0<=q<64 -> atwidth l 32 -> drives x 32 (choose q l) ->
 word st (id x)=if LdOwnerUpdate.allocated st q then packet st q else word st (id l).
Proof.
 intros Q L X. destruct (LdOwnerPins.valid _ Q) as (_&P&_).
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&A&_&_&_&_&_&_&U&_).
 pose proof (tap_bit _ _ H _ _ _ U) as F. rewrite A in F.
 unfold choose,op in X. rewrite A in X.
 exact (ExLoadMux.write _ _ H x _ _ (width_of _ _ _ X) (proj2
  (mux _ _ H _ _ _ _ _ _ _ _ (packet st q) (word st (id l)) X ltac:(lia) F
    (StqWrite.fragment d st H _ 54 7 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P)
    (PhysicalPc.get _ _ H _ _ _ _ L)))).
Qed.
Lemma advanced q:0<=q<64 -> LdOwnerUpdate.allocated st q=false ->
 word st (id (pre (NpcDeepLdGate.route q)))=word st (id (earlier (NpcDeepLdGate.route q))).
Proof.
 intros Q V. destruct (NpcDeepLdGate.valid _ Q) as (_&_&A&_&_&_&_&_&E&U&_&_&_&_&_&_&_&_&_&D).
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 1 (word st (id (earlier (NpcDeepLdGate.route q)))) D ltac:(lia)
   (tap_bit _ _ H _ _ _ U) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ E)) as X.
 rewrite (ExLoadMux.write _ _ H (pre (NpcDeepLdGate.route q)) _ _ (width_of _ _ _ D) (proj2 X)),A.
 unfold LdOwnerUpdate.allocated,StqWrite.flag_of in V. now rewrite V.
Qed.
Lemma filtered q k:0<=q<64 -> 0<=k<32 -> StqFastTypeQBClear.cleared st k=false ->
 Z.testbit (word st (id (upd (route q)))) k=Z.testbit (bits st q) k.
Proof.
 intros Q I C. destruct (valid q Q) as (A&_&_&_&_&_&_&_&_&_&_&_&U&M&R&_).
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ (word st (id (masked (route q)))) (bits st q) U ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M))
   (PhysicalPc.get _ _ H _ _ _ _ R)) as X.
 rewrite (ExLoadMux.write _ _ H (upd (route q)) _ _ (width_of _ _ _ U) (proj2 X)).
 destruct (flag _ _);[|reflexivity].
 pose proof (ExLoadBits.drive d st H (masked (route q)) 32
   (VExprBinOp VBinBAnd (op (dep (route q))) (node 157134)) _ ltac:(lia) M
   (ExLoadBits.conjunction d st 32 _ _ _ _
      (ExLoadBits.from_good _ _ 32 (op (dep (route q))) _ (PhysicalPc.get _ _ H _ _ _ _ R))
      (ExLoadBits.from_good d st 32 (node 157134) _ (PhysicalPc.get d st H 157134 32 5 885 ltac:(vm_compute;auto)))) k I) as Z0.
 unfold ExLoadBits.test in Z0. rewrite Z0,(StqFastTypeQBClear.inverted d st H _ I),C,andb_true_r. reflexivity.
Qed.
Lemma cancel q:0<=q<64 -> NpcDeepLdState.busy st q=true -> LdOwnerUpdate.allocated st q=false ->
 flag st 236994=true -> Z.land (bits st q) (word st 165934)<>0 ->
 NpcDeepLdFlush.value_in st q=0.
Proof.
 intros Q B A F X. apply Z.eqb_neq in X.
 destruct (valid q Q) as (U&V&W&Y&J&D&E&G&K&M&C&_&_&_&R&_).
 destruct (NpcDeepLdGate.valid _ Q) as (_&T&_&Hc&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 pose proof (blocked _ _ _ _ _ _ R (width_of _ _ _ U) V W Y J) as Z0.
 pose proof (blocked _ _ _ _ _ _ (width_of _ _ _ C) (width_of _ _ _ D) E G K M) as Z1.
 unfold bits in X. unfold NpcDeepLdState.busy in B.
 rewrite (disj4 _ _ Hc U),T,B,F,X in Z0.
 rewrite (disj4 _ _ (width_of _ _ _ P) D),(choose_value q _ _ Q R C),A,(advanced q Q A),F,X in Z1.
 destruct (NpcDeepLdFlush.alive_reset _ _ H _ Q) as (O&L&N).
 rewrite Z0,orb_true_r in O. rewrite Z1 in L. rewrite O,andb_false_r in N.
 unfold NpcDeepLdFlush.value_in. rewrite N,L,A.
 destruct (NpcDeepLdFlush.replay st q) eqn:U0.
 - pose proof (proj2 (NpcDeepLdFlush.replayed _ _ H _ Q U0)) as R0. rewrite O in R0. discriminate.
 - destruct (flag st 89879);[reflexivity|].
   destruct (word st (id (earlier (NpcDeepLdGate.route q)))=?0) eqn:S;[now apply Z.eqb_eq|reflexivity].
Qed.
End Circuit.
Theorem step init env s t q: DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in
 bits (fst(s(S t))) q=if LdOwnerUpdate.allocated st q then packet st q else word st (id (upd (route q))).
Proof.
 intros L Q st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (valid q Q) as (_&_&_&_&_&_&_&_&_&_&_&D&E&_&_&A).
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as [W V].
 pose proof (U _ _ _ A eq_refl eq_refl _ (resize_same d st 32 (op (nxt (route q))) _ ltac:(lia) W V)) as F.
 cbn [RV.lhs] in F. unfold bits,word at 1. rewrite F. exact (choose_value _ _ H _ _ _ Q (width_of _ _ _ E) D).
Qed.
Theorem clear init env s t q : DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in NpcDeepLdState.busy st q=true -> LdOwnerUpdate.allocated st q=false ->
 NpcDeepLdState.busy (fst(s(S t))) q=true -> flag st 236994=true -> Z.land (bits st q) (word st 165934)=0.
Proof.
 intros L Q st B A T F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (Z.eq_dec (Z.land (bits st q) (word st 165934)) 0) as [Y|Y];[exact Y|].
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q T)) as X.
 unfold NpcDeepLdState.busy in T.
 change (word (fst(s(S t))) (LdOwnerRead.ff q 24)=word st (id (incoming q))) in X.
 unfold st in X. rewrite X,(NpcDeepLdFlush.forward _ _ H _ Q),(cancel _ _ H _ Q B A F Y) in T. discriminate.
Qed.
End NpcDeepLdCut.
