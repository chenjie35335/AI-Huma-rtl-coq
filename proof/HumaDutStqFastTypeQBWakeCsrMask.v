From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqActive HumaDutNpcDeepLdIqWakePins HumaDutPc
 HumaDutStqWrite.
From Huma Require Import HumaDutGprIqOrder HumaDutGprIqExclusive HumaDutCsrPathRowDispatch HumaDutTrace
 HumaDutStqFastTypeQBWakeCsrThird HumaDutStqFastTypeQBWakeCsrRequest.
Module StqFastTypeQBWakeCsrMask.
Import NpcDeepLdIqWakePins StqFastTypeQBWakeCsrRequest.
Definition pack:=let f:=fun j=>Field 1 (GprIqLayout.full (request j) 1) in
 Cat (Cat (f 6%nat) (Cat (f 5%nat) (f 4%nat))) (Cat (Cat (f 3%nat) (f 2%nat)) (Cat (f 1%nat) (f O))).
Lemma valid:well (pack).
Proof. apply (MatchExtract.checked [744]%nat). vm_compute;reflexivity. Qed.
Lemma get d st l: observed d st -> (l<7)%nat ->
 Z.testbit (MatchTree.contents st (pack)) (Z.of_nat l)=flag st (id (request l)).
Proof.
 intros H U. rewrite <- Reclaim.extract by lia.
 change ((cut (MatchTree.contents st (pack)) (Z.of_nat l) 1=?1)=flag st (id (request l))).
 assert (D:seek (pack) (Z.of_nat l) 1=Some (id (request l),0)).
 { do 7 (destruct l;[reflexivity|]);lia. }
 rewrite (extract st (pack) (Z.of_nat l) 1 (id (request l)) 0 (valid) ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat l+1<=7);lia) D).
 assert (A:atwidth (request l) 1).
 { do 7 (destruct l;[vm_compute;auto|]);lia. }
 unfold cut. rewrite StqWrite.cut_zero by lia. rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ A))). reflexivity.
Qed.
Lemma zero init env s p : DutTrace.legal init env s (S p) ->
 StqFastTypeQBWakeCsrThird.incoming (fst(s(S p)))=false.
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=fst(s(S p))) in *.
 pose proof (proj2 (in_seq 64 0 O) ltac:(lia)) as K.
 pose proof (MatchExtract.checked _ _ (proj1 (forallb_forall _ _) GprIqActive.valid _ K)) as V.
 assert (D:drives (pt 17298 768 703) 7 (VExprBinOp VBinBAnd (expr (GprIqActive.bus O)) (expr pack))) by (vm_compute;reflexivity).
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 7 ltac:(lia) _ _ _ _ (evaluate _ _ _ H V) (evaluate _ _ _ H valid))) as [N Y].
 set (x:=Z.land (MatchTree.contents st (GprIqActive.bus O)) (MatchTree.contents st pack)) in *.
 assert (A:x=0).
 { apply Z.bits_inj. intro a. rewrite Z.bits_0.
   destruct (Z_lt_ge_dec a 0);[apply Z.testbit_neg_r;lia|].
   destruct (Z_lt_ge_dec a 7) as [Lt|Ge].
   2:{ rewrite <-(Z.mod_small _ _ N). apply Z.mod_pow2_bits_high;lia. }
   set (l:=Z.to_nat a). assert (P:(l<7)%nat) by (unfold l;lia).
   replace a with (Z.of_nat l) by (unfold l;lia). unfold x.
   rewrite Z.land_spec,(get _ _ _ H P),<- Reclaim.extract by lia.
   change ((cut (MatchTree.contents st (GprIqActive.bus O)) (Z.of_nat l) 1=?1) && flag st (id (request l))=false).
   rewrite (extract st _ (Z.of_nat l) 1 _ _ V ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat l+1<=7);lia)
     (GprIqActive.member O l P)).
   destruct (_=?1) eqn:X;[|reflexivity].
   pose proof (MatchFtqBus.same _ _ _ _ _ (GprIqOrder.sent _ _ H l P)) as W.
   change ((bitSlice (word st (id (GprIqExclusive.pin l))) (Z.of_nat O) (Z.of_nat O+1)=?1)=true) in X.
   rewrite Reclaim.extract,W,Z.land_spec in X by lia.
   unfold GprIqOrder.bits in X. destruct (flag st (id (GprIqExclusive.valid l))) eqn:F.
   - destruct (CsrPathRowDispatch.recover _ _ _ H P F) as (m&M&R&_).
     exact (StqFastTypeQBWakeCsrRequest.clear _ _ _ _ _ _ L (proj1 M) R).
   - rewrite Z.bits_0,andb_false_r in X. discriminate. }
 rewrite A in Y.
 assert (R:PhysicalGuard.read d st 17299 false).
 { apply (compute _ _ H 17299 1 775 425 (VExprUniOp VUniOr (op (pt 17298 768 703))) _ ltac:(vm_compute;reflexivity)).
   unfold ev in Y |- *. unfold op,HumaNative.node,RV.resize,RV.cast in Y |- *. cbn [evalExpr] in Y |- *. rewrite Y. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ R).
Qed.
End StqFastTypeQBWakeCsrMask.
