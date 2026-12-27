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
Module CsrPathAllow.
Import ExMulWinner StatusBits ExMulMask.
Lemma bits a b c d e f : 0<=b<2 -> 0<=c<2^32 ->
 let x:=parts a (parts (parts (parts (parts b c 1 32) d 33 12) e 45 46) f 91 55) 47 146 in
 field x 113 32=c /\ field x 145 1=b.
Proof.
 intros B C x. unfold x. split.
 - apply ExMulResult.field_ext;[lia|lia|exact C|]. intros i I. repeat ExMulResult.step_bit. f_equal;lia.
 - apply ExMulResult.field_ext;[lia|lia|exact B|]. intros i I. repeat ExMulResult.step_bit. f_equal;lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma clear : flag st 52768=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52769) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236675 32 None 849 703) (L 52762 59 114) (L 52763 100 106)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52764 105 896 236994 52763 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52767 110 376 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52768 296 94 52765 52767 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52765 295 38 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236675) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236675 32 849 703 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52769 23 730 _ _
    (CsrNormalData.clear_bits d st (node 236675) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma fields : flag st 52768=true -> flag st 52753=false -> flag st 56672=false ->
 field (word st 53201) 113 32=word st 52769 /\ field (word st 53201) 145 1=word st 236676.
Proof.
 intros C A M. rewrite (CsrPathResult.winner _ _ H C A M). unfold packet53200.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ /\ _ =>
 exact (bits (data st a) (word st 236676) (word st 52769) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236676 1 849 704 ltac:(vm_compute;auto)))
   (proj1 (PhysicalPc.get _ _ H 52769 32 23 730 ltac:(vm_compute;auto)))) end.
Qed.
Lemma packet w : id (WbRob.packet w)=53201 ->
 flag st PhysicalGuard.running=true -> flag st 89879=false ->
 flag st 52768=true -> flag st 52753=false -> flag st 56672=false ->
 WbRobPacket.allowed st w=true /\
 WbRobPacket.writes st w=flag st 236676 /\ WbRob.regtag st w=word st 236677.
Proof.
 intros P R N C A M. destruct (fields C A M) as [X Y].
 unfold WbRobPacket.allowed,WbRobPacket.writes,WbRob.regtag,WbRob.slot,pick,t.
 cbn [offset]. rewrite P,R,N.
 change (negb (flag st 236994 && negb (Z.land (field (word st 53201) 113 32) (word st 165934)=?0))=true /\
 (field (word st 53201) 145 1=?1)=flag st 236676 /\ field (word st 53201) 146 7=word st 236677).
 rewrite X,Y. exact (conj (clear C) (conj eq_refl (CsrPathResult.tag _ _ H C A M))).
Qed.
End Circuit.
End CsrPathAllow.
