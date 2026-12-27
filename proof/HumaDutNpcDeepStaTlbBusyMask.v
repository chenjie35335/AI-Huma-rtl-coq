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
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutNpcDeepStaTlbBusyPins HumaDutStqFastTypeQBWakeSelect.
Import Bus NpcDeepStaTlbBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutNpcDeepStaTlbBusyEdge HumaDutCapture.
Import NpcDeepStaTlbBusyEdge NativeStore.
From Huma Require Import HumaDutNpcDeepStaTlbBusyBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeAmoBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbBusyHistory HumaDutStqFastTypeQBWidthExclusive HumaDutStqFastTypeAmoWrite HumaDutSelect.
Module NpcDeepStaTlbBusyMask.
Module B:=StqFastTypeAmoBus.
Definition bundle (f:nat->tap):=B.Cat (B.Cat (B.Wire 1 (f 3%nat)) (B.Wire 1 (f 2%nat))) (B.Cat (B.Wire 1 (f 1%nat)) (B.Wire 1 (f 0%nat))).
Definition request l:=nth l [L 27455 744 1059;L 27467 744 1062;L 27481 745 47;L 27494 745 50] z.
Definition feed l:=let x:=request l in Tap (id x) 1 None (ReadZero.page x) (idx x).
Definition mask i l:= ReadZero.t (StqFastTypeQBWidthSelect.write l) 64 (Z.of_nat i).
Definition bits i:=nth i [(L 27549 752 135);(L 27606 752 136);(L 27663 752 137);(L 27720 752 138);(L 27777 752 139);(L 27833 752 140);(L 27890 752 141);(L 27947 752 142);(L 28004 752 143);(L 28060 752 144);(L 28116 752 145);(L 28173 752 146);(L 28229 752 147);(L 28285 752 148);(L 28343 752 149);(L 28400 752 150);(L 28457 752 151);(L 28514 752 152);(L 28572 752 153);(L 28631 752 154);(L 28690 752 155);(L 28748 752 156);(L 28806 752 157);(L 28865 752 158);(L 28923 752 159);(L 28979 752 160);(L 29036 752 161);(L 29093 752 162);(L 29150 752 163);(L 29207 752 164);(L 29263 752 165);(L 29320 752 166);(L 29378 752 167);(L 29434 752 168);(L 29490 752 169);(L 29547 752 170);(L 29605 752 171);(L 29661 752 172);(L 29717 752 173);(L 29775 752 174);(L 29832 752 175);(L 29888 752 176);(L 29945 752 177);(L 30001 752 178);(L 30058 752 179);(L 30115 752 180);(L 30173 752 181);(L 30231 752 182);(L 30290 752 183);(L 30349 752 184);(L 30408 752 185);(L 30466 752 186);(L 30523 752 187);(L 30580 752 188);(L 30637 752 189);(L 30693 752 190);(L 30750 752 191);(L 30807 752 192);(L 30864 752 193);(L 30921 752 194);(L 30977 752 195);(L 31034 752 196);(L 31092 752 197);(L 31148 752 198)] z.
Lemma valid : B.valid (bundle feed).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_mask i:(i<64)%nat -> B.valid (bundle (mask i)).
Proof.
 intros I. assert (P:forall l,(l<4)%nat -> B.valid (B.Wire 1 (mask i l))).
 { intros l J. split;[lia|]. split.
   - do 4 (destruct l;[vm_compute;auto|]);lia.
   - change (0<=Z.of_nat i /\ Z.of_nat i+1<=64 /\ 64<2^32). lia. }
 unfold bundle. split;[|split].
 - refine (conj (P 3%nat ltac:(lia)) (conj (P 2%nat ltac:(lia)) _)). cbn [B.width]. lia.
 - refine (conj (P 1%nat ltac:(lia)) (conj (P 0%nat ltac:(lia)) _)). cbn [B.width]. lia.
 - cbn [B.width]. lia.
Qed.
Definition spec_b f i:=
 StqFastTypeQBDMask.drives_b f (bits i) 4 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle feed))) &&
 StqFastTypeQBDMask.drives_b f (birth (line i)) 1 (VExprUniOp VUniOr (op (bits i))).
Lemma verified : let f:=WbRobMask.cache [752;755]%nat in forallb (spec_b f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma spec i:(i<64)%nat ->
 drives (bits i) 4 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle feed))) /\
 drives (birth (line i)) 1 (VExprUniOp VUniOr (op (bits i))).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 destruct (andb_prop _ _ X) as [D E]. exact (conj (StqFastTypeQBDMask.drives_ok _ _ _ _ D) (StqFastTypeQBDMask.drives_ok _ _ _ _ E)).
Qed.
Lemma extract d st f l : observed d st -> B.valid (bundle f) -> (l<4)%nat ->
 Z.testbit (B.val st (bundle f)) (Z.of_nat l)=(pick st 1 (f l)=?1).
Proof.
 intros H V L0. rewrite <- Reclaim.extract by lia.
 change ((StqWrite.cut (B.val st (bundle f)) (Z.of_nat l) 1=?1)=(pick st 1 (f l)=?1)).
 rewrite (B.slice _ _ (bundle f) (Z.of_nat l) 1 (Some (f l)) H V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat l+1<=4);lia) ltac:(do 4 (destruct l;[reflexivity|]);lia)). reflexivity.
Qed.
Theorem chosen d st i l : observed d st -> (i<64)%nat -> (l<4)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) l -> incoming st i=false ->
 flag st (id (request l))=false.
Proof.
 intros H I L0 X Z. destruct (spec _ I) as [D E].
 pose proof (StqFastTypeQBWidthExclusive.selected _ _ _ I L0 X) as A.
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
 rewrite Reclaim.extract in W by lia. change (Z.testbit (word st (id (StqFastTypeQBWidthSelect.write l))) (Z.of_nat i)=true) in A.
 rewrite A in W. exact W.
Qed.
End NpcDeepStaTlbBusyMask.

