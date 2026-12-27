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
From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeAmoTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutPipelineBruBusyPins HumaDutStqFastTypeQBWakeSelect.
Import Bus PipelineBruBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutPipelineBruBusyEdge HumaDutCapture.
Import PipelineBruBusyEdge NativeStore.
From Huma Require Import HumaDutPipelineBruBusyBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeAmoBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWidthExclusive HumaDutStqFastTypeAmoWrite HumaDutSelect.
From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage.
Module PipelineBruBusyMask.

Module B:=StqFastTypeAmoBus.
Definition bundle (f:nat->tap):=B.Cat (B.Wire 1 (f 4%nat)) (B.Cat (B.Cat (B.Wire 1 (f 3%nat)) (B.Wire 1 (f 2%nat))) (B.Cat (B.Wire 1 (f 1%nat)) (B.Wire 1 (f 0%nat)))).
Definition request (side:bool) l:=nth l (if side then [(L 32723 745 82);(L 32735 745 85);(L 32748 745 120);(L 32760 745 123);(L 32773 745 126)] else [(L 32719 745 81);(L 32731 745 84);(L 32744 745 119);(L 32756 745 122);(L 32769 745 125)]) z.
Definition feed (side:bool) l:=let x:=request side l in Tap (id x) 1 None (ReadZero.page x) (idx x).
Definition mask i l:= NpcDeepIqLayout.put i l.
Definition bits (side:bool) i:=nth i (if side then [(L 32840 753 114);(L 32901 753 115);(L 32960 753 116);(L 33019 753 117);(L 33081 753 118);(L 33143 753 119);(L 33204 753 120);(L 33265 753 121);(L 33327 753 122);(L 33389 753 123);(L 33450 753 124);(L 33511 753 125);(L 33571 753 126);(L 33631 753 127);(L 33691 753 128);(L 33750 753 129);(L 33810 753 130);(L 33869 753 131);(L 33928 753 132);(L 33988 753 133);(L 34048 753 134);(L 34109 753 135);(L 34169 753 136);(L 34228 753 137);(L 34289 753 138);(L 34349 753 139);(L 34409 753 140);(L 34468 753 141);(L 34528 753 142);(L 34589 753 143);(L 34649 753 144);(L 34710 753 145)] else [(L 32834 753 82);(L 32894 753 83);(L 32954 753 84);(L 33013 753 85);(L 33074 753 86);(L 33136 753 87);(L 33197 753 88);(L 33259 753 89);(L 33321 753 90);(L 33383 753 91);(L 33444 753 92);(L 33504 753 93);(L 33565 753 94);(L 33625 753 95);(L 33685 753 96);(L 33744 753 97);(L 33803 753 98);(L 33863 753 99);(L 33922 753 100);(L 33982 753 101);(L 34042 753 102);(L 34102 753 103);(L 34163 753 104);(L 34222 753 105);(L 34282 753 106);(L 34342 753 107);(L 34402 753 108);(L 34462 753 109);(L 34522 753 110);(L 34583 753 111);(L 34642 753 112);(L 34703 753 113)]) z.
Lemma valid (side:bool) : B.valid (bundle (feed side)).
Proof. destruct side;vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_mask i:(i<32)%nat -> B.valid (bundle (mask i)).
Proof.
 intros I. assert (P:forall l,(l<5)%nat -> B.valid (B.Wire 1 (mask i l))).
 { intros l J. split;[lia|]. split.
   - do 5 (destruct l;[vm_compute;auto|]);lia.
   - change (0<=Z.of_nat i /\ Z.of_nat i+1<=32 /\ 32<2^32). lia. }
 unfold bundle. split;[|split].
 - apply P;lia.
 - split;[|split].
   + refine (conj (P 3%nat ltac:(lia)) (conj (P 2%nat ltac:(lia)) _)). cbn [B.width]. lia.
   + refine (conj (P 1%nat ltac:(lia)) (conj (P 0%nat ltac:(lia)) _)). cbn [B.width]. lia.
   + cbn [B.width]. lia.
 - cbn [B.width]. lia.
Qed.
Definition spec_b (side:bool) f i:=
 StqFastTypeQBDMask.drives_b f (bits side i) 5 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle (feed side)))) &&
 StqFastTypeQBDMask.drives_b f (birth (line side i)) 1 (VExprUniOp VUniOr (op (bits side i))).
Lemma verified (side:bool) : let f:=WbRobMask.cache [753;756]%nat in forallb (spec_b side f) (seq 0 32)=true.
Proof. destruct side;vm_compute;reflexivity. Qed.
Lemma spec (side:bool) i:(i<32)%nat ->
 drives (bits side i) 5 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle (feed side)))) /\
 drives (birth (line side i)) 1 (VExprUniOp VUniOr (op (bits side i))).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) (verified side) i (proj2 (in_seq 32 0 i) ltac:(lia))) as X.
 destruct (andb_prop _ _ X) as [D E]. exact (conj (StqFastTypeQBDMask.drives_ok _ _ _ _ D) (StqFastTypeQBDMask.drives_ok _ _ _ _ E)).
Qed.
Lemma extract d st f l : observed d st -> B.valid (bundle f) -> (l<5)%nat ->
 Z.testbit (B.val st (bundle f)) (Z.of_nat l)=(pick st 1 (f l)=?1).
Proof.
 intros H V L0. rewrite <- Reclaim.extract by lia.
 change ((StqWrite.cut (B.val st (bundle f)) (Z.of_nat l) 1=?1)=(pick st 1 (f l)=?1)).
 rewrite (B.slice _ _ (bundle f) (Z.of_nat l) 1 (Some (f l)) H V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat l+1<=5);lia) ltac:(do 5 (destruct l;[reflexivity|]);lia)). reflexivity.
Qed.
Theorem chosen (side:bool) d st i l : observed d st -> (i<32)%nat -> (l<5)%nat ->
 pick st 1 (NpcDeepIqLayout.put i l)=1 -> incoming side st i=false ->
 flag st (id (request side l))=false.
Proof.
 intros H I L0 X Z. destruct (spec side _ I) as [D E].

 pose proof (valid_mask _ I) as V.
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 5 ltac:(lia) _ _ _ _ (B.evaluate _ _ _ H V) (B.evaluate _ _ _ H (valid side)))) as [N Y].
 set (b:=Z.land (B.val st (bundle (mask i))) (B.val st (bundle (feed side)))) in *.
 assert (G:PhysicalGuard.read d st (id (birth (line side i))) (negb (b=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op in *. cbn [evalExpr] in Y |- *.
   rewrite Y. change (value 1 (Z.land ((Z.b2z (negb ((b mod 2^5)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (b=?0)))).
   rewrite (Z.mod_small _ _ N). destruct (b=?0);reflexivity. }
 unfold incoming in Z. rewrite (ReadRoute.bit_value _ _ _ _ G),negb_false_iff,Z.eqb_eq in Z.
 pose proof (f_equal (fun x=>Z.testbit x (Z.of_nat l)) Z) as W. cbv beta in W. unfold b in W.
 rewrite Z.land_spec,Z.bits_0,(extract _ _ _ _ H V L0),(extract _ _ _ _ H (valid side) L0) in W.
 unfold mask in W. rewrite X,Z.eqb_refl,andb_true_l in W. exact W.
Qed.

End PipelineBruBusyMask.
