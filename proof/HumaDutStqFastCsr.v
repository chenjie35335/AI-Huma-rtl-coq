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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalData HumaDutCsrWrite HumaDutWbRobPacket HumaDutWbRob.

From Huma Require Import HumaDutCsrPathAllow HumaDutStqFastGate HumaDutStqDataMerge.
Module StqFastCsr.
Import ExMulWinner StatusBits ExMulMask StqFastGate.
Definition chosen st:=flag st 52753 || flag st 56672.
Section Run.
Context {d st:State} (H:observed d st) (C:flag st 52768=true) (A:flag st 52753=false) (M:flag st 56672=false).
Lemma nil_packet v y lo : field (parts (parts v (parts 0 y 39 7) 1 46) lo 47 146) 160 32=0.
Proof.
 apply ExMulResult.field_ext;try lia. intros i I. repeat ExMulResult.step_bit.
 now rewrite !Z.bits_0.
Qed.
Lemma nil_data v y lo : width v=1 -> width y=7 -> width lo=146 ->
 field (data st (Cat (Cat v (Cat (Lit 39 0) y)) lo)) 160 32=0.
Proof.
 intros V Y Z. cbn [data width]. rewrite V,Y,Z. apply nil_packet.
Qed.
Lemma zero : field (word st 53201) 160 32=0.
Proof.
 rewrite (CsrPathResult.winner _ _ H C A M). unfold packet53200.
 match goal with |- field (data _ (Cat _ ?lo)) _ _ = _ =>
   exact (nil_data (pin 52768 296 94 1) (pin 236677 849 705 7) lo eq_refl eq_refl eq_refl) end.
Qed.
Lemma source : word st 53437=word st 53428.
Proof.
 pose proof (CsrPathResult.granted _ _ H C A M) as P.
 assert (U:PhysicalGuard.read d st 53202 true).
 { apply (Frame.compute _ _ H 53202 1 352 180
        (VExprUniOp VUniOr (join 3 2 (VExprPriSelectConstRange (node 53194)
           (RV.num 2) (RV.num 2)) (RV.lit 2 0))) 1 ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
 pose proof (ArbExec.path d st ExMulResult.lane0
    (ArbExec.Route (ArbExec.packed 53201 380 774 146) (L 53437 382 261) (L 53436 355 257)
      ArbExec.bypass (ArbExec.packed 53201 380 774 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
 change (word st 53437 = if flag st 53436 then word st 57202 else field (word st 53201) 160 32) in Q.
 rewrite zero,(ArbInteger.exact_select d st H 53436) in Q.
 change (word st 53437=if flag st 53202 && flag st 53424 then word st 57202 else 0) in Q.
 rewrite (ReadRoute.bit_value _ _ _ _ U) in Q.
 destruct (LoadLogic.mux d st H 53428 380 141 32 53424 (node 57202) (RV.lit 32 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 53424 296 937 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 57202 32 378 18 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as [_ X].
 change (rd d st 53428 = value 32 (if flag st 53424 then word st 57202 else 0)) in X.
 rewrite (proj1 (typed _ _ H 380 141 53428 32 ltac:(vm_compute;auto))) in X.
 rewrite Q. unfold word at 2. rewrite X. reflexivity.
Qed.
Lemma valid : flag st 53196=true.
Proof.
 assert (B:PhysicalGuard.read d st 53196 true).
 { pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as U. rewrite A in U.
   pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as W. rewrite M in W.
   pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
   apply (Frame.compute _ _ H 53196 1 343 2
      (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 1
      ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,W,Z.
   rewrite U,W,Z. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ B).
Qed.
End Run.
Theorem hit d st a : observed d st -> chosen st=false -> StqDataMerge.hit st a (feed 24)=true ->
 (word st 53437=word st 53428 /\ field (word st 53201) 146 7=word st 236677) /\
 (flag st 53196=true /\ field (word st 53201) 145 1=1) /\
 (flag st 236994=true -> Z.land (field (word st 53201) 113 32) (word st 165934)=0).
Proof.
 intros H X G. unfold chosen in X. apply orb_false_iff in X as [A M].
 pose proof (grant24 _ _ _ H G) as C.
 destruct (CsrPathAllow.fields _ _ H C A M) as [K E].
 split;[exact (conj (source H C A M) (CsrPathResult.tag _ _ H C A M))|].
 split.
 - split;[exact (valid H C A M)|]. rewrite E.
   apply andb_true_iff in G as [G _]. change (flag st 34853=true) in G.
   rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 34853 296 934 52768 236676 _ _
     ltac:(vm_compute;reflexivity) (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto))
     (tap_bit _ _ H 236676 849 704 ltac:(vm_compute;auto)))) in G.
   apply andb_true_iff in G as [_ Y]. exact (proj1 (Z.eqb_eq _ _) Y).
 - intro R. pose proof (CsrPathAllow.clear _ _ H C) as T. rewrite R in T. cbn [andb] in T.
   rewrite negb_involutive,Z.eqb_eq in T. now rewrite K.
Qed.
End StqFastCsr.
