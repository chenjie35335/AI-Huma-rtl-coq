From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutStqFastTypeQBWakePins HumaDutStqFastTypeQBWakeSelect.
Import Bus StqFastTypeQBWakePins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutStqFastTypeQBWakeEdge HumaDutCapture.
Import StqFastTypeQBWakeEdge NativeStore.
From Huma Require Import HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWakeHistory HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite HumaDutSelect.
Module StqFastTypeQBWakeMask.
Module B:=StqFastTypeQBStdBus.
Definition bundle (f:nat->tap):=B.Cat (B.Cat (B.Wire 1 (f 3%nat)) (B.Wire 1 (f 2%nat))) (B.Cat (B.Wire 1 (f 1%nat)) (B.Wire 1 (f 0%nat))).
Definition request l:=nth l [L 31467 745 54;L 31479 745 57;L 31492 745 76;L 31504 745 79] z.
Definition feed l:=let x:=request l in Tap (id x) 1 None (ReadZero.page x) (idx x).
Definition mask i l:= ReadZero.t (StqFastTypeQBDSelect.write l) 16 (Z.of_nat i).
Definition bits i:=nth i [(L 31562 753 18);(L 31620 753 19);(L 31679 753 20);(L 31738 753 21);(L 31796 753 22);(L 31854 753 23);(L 31912 753 24);(L 31970 753 25);(L 32026 753 26);(L 32083 753 27);(L 32140 753 28);(L 32197 753 29);(L 32255 753 30);(L 32311 753 31);(L 32367 753 32);(L 32424 753 33)] z.
Lemma valid : B.valid (bundle feed).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_mask i:(i<16)%nat -> B.valid (bundle (mask i)).
Proof.
 intros I. assert (P:forall l,(l<4)%nat -> B.valid (B.Wire 1 (mask i l))).
 { intros l J. split;[lia|]. split.
   - do 4 (destruct l;[vm_compute;auto|]);lia.
   - change (0<=Z.of_nat i /\ Z.of_nat i+1<=16 /\ 16<2^32). lia. }
 unfold bundle. split;[|split].
 - refine (conj (P 3%nat ltac:(lia)) (conj (P 2%nat ltac:(lia)) _)). cbn [B.width]. lia.
 - refine (conj (P 1%nat ltac:(lia)) (conj (P 0%nat ltac:(lia)) _)). cbn [B.width]. lia.
 - cbn [B.width]. lia.
Qed.
Lemma spec i:(i<16)%nat ->
 drives (bits i) 4 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle feed))) /\
 drives (birth (line i)) 1 (VExprUniOp VUniOr (op (bits i))).
Proof. do 16 (destruct i;[intros;vm_compute;split;reflexivity|]);lia. Qed.
Lemma extract d st f l : observed d st -> B.valid (bundle f) -> (l<4)%nat ->
 Z.testbit (B.val st (bundle f)) (Z.of_nat l)=(pick st 1 (f l)=?1).
Proof.
 intros H V L0. rewrite <- Reclaim.extract by lia.
 change ((StqWrite.cut (B.val st (bundle f)) (Z.of_nat l) 1=?1)=(pick st 1 (f l)=?1)).
 rewrite (B.slice _ _ (bundle f) (Z.of_nat l) 1 (Some (f l)) H V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat l+1<=4);lia) ltac:(do 4 (destruct l;[reflexivity|]);lia)). reflexivity.
Qed.
Theorem chosen d st i l : observed d st -> (i<16)%nat -> (l<4)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) l -> incoming st i=false ->
 flag st (id (request l))=false.
Proof.
 intros H I L0 X Z. destruct (spec _ I) as [D E].
 pose proof (StqFastTypeQBDExclusive.selected _ _ _ I L0 X) as A.
 pose proof (valid_mask _ I) as V.
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 4 ltac:(lia) _ _ _ _ (B.evaluate _ _ _ H V) (B.evaluate _ _ _ H valid))) as [N Y].
 set (b:=Z.land (B.val st (bundle (mask i))) (B.val st (bundle feed))) in *.
 assert (G:PhysicalGuard.read d st (id (birth (line i))) (negb (b=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op in *. cbn [evalExpr] in Y |- *.
   rewrite Y. change (value 1 (Z.land ((Z.b2z (negb ((b mod 2^4)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (b=?0)))).
   rewrite (Z.mod_small _ _ N). destruct (b=?0);reflexivity. }
 unfold incoming in Z. rewrite (ReadRoute.bit_value _ _ _ _ G),negb_false_iff,Z.eqb_eq in Z.
 pose proof (f_equal (fun x=>Z.testbit x (Z.of_nat l)) Z) as W. cbv beta in W. unfold b in W.
 rewrite Z.land_spec,Z.bits_0,(extract _ _ _ _ H V L0),(extract _ _ _ _ H valid L0) in W.
 unfold mask,ReadZero.t,pick at 1 in W. cbn [offset key] in W.
 rewrite Reclaim.extract in W by lia. change (Z.testbit (word st (id (StqFastTypeQBDSelect.write l))) (Z.of_nat i)=true) in A.
 rewrite A in W. exact W.
Qed.
End StqFastTypeQBWakeMask.
