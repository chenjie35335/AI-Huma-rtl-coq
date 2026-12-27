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
From Huma Require Import HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits HumaDutExAluArb HumaDutCsrPathResult
 HumaDutExDivWin HumaDutExDivBus.
Module NpcDeepPartChoice.
Import ReadZero StatusBits ExMulMask.
Definition tag st p := field (word st p) 108 5.
Lemma low a b c d e f : 0<=c<2^5 ->
 field (parts a (parts (parts (parts b (parts c d 5 7) 33 12) e 45 46) f 91 55) 47 146) 108 5=c.
Proof.
 intro C. apply ExMulResult.field_ext;[lia|lia|exact C|].
 intros i I. repeat ExMulResult.step_bit. f_equal;lia.
Qed.
Lemma mul a b c : field (parts a (parts (parts b 14 40 5) c 45 108) 40 153) 108 5=14.
Proof.
 apply ExMulResult.field_ext;[lia|lia|lia|]. intros i I. repeat ExMulResult.step_bit. f_equal;lia.
Qed.
Lemma div a b c d : field (parts a (parts b (parts (parts c 15 32 5) d 37 108) 47 145) 1 192) 108 5=15.
Proof.
 apply ExMulResult.field_ext;[lia|lia|lia|]. intros i I. repeat ExMulResult.step_bit. f_equal;lia.
Qed.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mul0: flag st 56672=true -> tag st 53201=14.
Proof. intro M. unfold tag. rewrite (ExMulWinner.winner53201 _ _ H M). apply (mul _ _ _). Qed.
Lemma mul2: flag st 56756=true -> tag st 53218=14.
Proof. intro M. unfold tag. rewrite (ExMulWinner.winner53218 _ _ H M). apply (mul _ _ _). Qed.
Lemma div1: flag st 56811=true -> tag st 53210=15.
Proof.
 intro M. pose proof (ExDivBus.packed_correct _ _ H _ _ _ _ ExDivBus.checked0 ExDivWin.checked0 M) as X.
 cbn [ExDivBus.port0 ExDivBus.port1 ExDivBus.packed id] in X. unfold tag. rewrite X. unfold ExDivBus.frame. apply div.
Qed.
Lemma div3: flag st 56890=true -> tag st 53226=15.
Proof.
 intro M. pose proof (ExDivBus.packed_correct _ _ H _ _ _ _ ExDivBus.checked1 ExDivWin.checked1 M) as X.
 cbn [ExDivBus.port0 ExDivBus.port1 ExDivBus.packed id] in X. unfold tag. rewrite X. unfold ExDivBus.frame. apply div.
Qed.
Lemma alu0: flag st 52753=true -> flag st 56672=false -> tag st 53201=word st 236575.
Proof.
 intros M N.
  destruct (ExAluArb.grant0 _ _ H M N) as (P & B & S).
  pose proof (ExAluArb.winner _ _ H 53194 3 (L 53199 379 184) _ _ _ _ ltac:(auto)
     ExMulWinner.row53197 ExMulWinner.row53198 ltac:(vm_compute;reflexivity) P) as J.
  assert (F:ev d st (ExMulMask.gate 53194 2)=value 1 0).
  { unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
  pose proof (ExMulMask.masked _ _ H 193 _ _ _ _ false ltac:(lia) (expand193 d st) ExMulWinner.row53200 F) as Q.
  pose proof (merge _ _ H 193 (L 53201 380 774) (L 53199 379 184) (L 53200 352 179)
    _ ltac:(lia) ltac:(vm_compute;reflexivity) J Q) as R.
  pose proof (ExMulWinner.read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) R) as X.
  change (word st 53201=data st candidate0) in X.
  unfold tag. rewrite X. unfold candidate0, ExAluWinner.fmt.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat ?b (Cat _ ?u)) ?v) ?w))) _ _ = _ =>
 exact (low (data st a) (data st b) (word st 236575) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236575 5 849 603 ltac:(vm_compute;auto)))) end.
Qed.
Lemma alu1: flag st 52804=true -> flag st 56811=false -> tag st 53210=word st 236749.
Proof.
 intros M N.
  destruct (ExAluArb.grant _ _ H (L 52804 296 96) (L 56811 315 301) (L 53204 322 698) (L 53205 325 124) (L 53206 329 394) (L 53207 322 699)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  pose proof (ExAluArb.winner _ _ H 53206 2 (L 53210 379 185) _ _ _ _ ltac:(auto)
     HumaDutExAluPath1.peer1 HumaDutExAluPath1.main1 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53210 379 185) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53210=data st candidate1) in X.
  unfold tag. rewrite X. unfold candidate1, ExAluWinner.fmt.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat ?b (Cat _ ?u)) ?v) ?w))) _ _ = _ =>
 exact (low (data st a) (data st b) (word st 236749) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236749 5 849 777 ltac:(vm_compute;auto)))) end.
Qed.
Lemma alu2: flag st 52840=true -> flag st 56756=false -> tag st 53218=word st 236807.
Proof.
 intros M N.
  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  pose proof (ExAluArb.winner _ _ H 53214 2 (L 53218 379 186) _ _ _ _ ltac:(auto)
     ExMulWinner.row53216 ExMulWinner.row53217 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53218 379 186) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53218=data st candidate2) in X.
  unfold tag. rewrite X. unfold candidate2, ExAluWinner.fmt.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat ?b (Cat _ ?u)) ?v) ?w))) _ _ = _ =>
 exact (low (data st a) (data st b) (word st 236807) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236807 5 849 835 ltac:(vm_compute;auto)))) end.
Qed.
Lemma alu3: flag st 52877=true -> flag st 56890=false -> tag st 53226=word st 236865.
Proof.
 intros M N.
  destruct (ExAluArb.grant _ _ H (L 52877 296 100) (L 56890 315 304) (L 53219 322 702) (L 53220 325 147) (L 53222 329 415) (L 53223 322 703)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  pose proof (ExAluArb.winner _ _ H 53222 2 (L 53226 379 187) _ _ _ _ ltac:(auto)
     HumaDutExAluPath3.peer3 HumaDutExAluPath3.main3 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53226 379 187) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53226=data st candidate3) in X.
  unfold tag. rewrite X. unfold candidate3, ExAluWinner.fmt.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat ?b (Cat _ ?u)) ?v) ?w))) _ _ = _ =>
 exact (low (data st a) (data st b) (word st 236865) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236865 5 849 893 ltac:(vm_compute;auto)))) end.
Qed.
Lemma csr: flag st 52768=true -> flag st 52753=false -> flag st 56672=false -> tag st 53201=word st 236691.
Proof.
 intros C A M. unfold tag. rewrite (CsrPathResult.winner _ _ H C A M). unfold ExMulWinner.packet53200.
 match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat ?b (Cat _ ?u)) ?v) ?w))) _ _ = _ =>
 exact (low (data st a) (data st b) (word st 236691) (data st u) (data st v) (data st w)
   (proj1 (PhysicalPc.get _ _ H 236691 5 849 719 ltac:(vm_compute;auto)))) end.
Qed.
End Gates.
End NpcDeepPartChoice.
