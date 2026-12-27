From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepJalIbLayout.
Import NpcDeepJalIbLayout.

From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
Module NpcDeepJalIbAgeReduce.
Definition bpin i:=nth i [(L 125698 374 37);(L 125985 374 46);(L 126287 374 55);(L 126547 374 64);
 (L 126861 375 6);(L 127137 375 15);(L 127411 375 24);(L 127721 375 33)] (L 0 0 0).
Definition valid_pin r:=if Nat.ltb r 64 then enable r else bpin (r-64)%nat.
Definition bus r:=let v j:=op (cell_at r j) in Select.tree 1 (v 7%nat) (v 6%nat) (v 5%nat) (v 4%nat)
 (v 3%nat) (v 2%nat) (v 1%nat) (v 0%nat).
Definition pages:=[365;366;367;368;369;370;371;372;373;374;375]%nat.
Lemma cert:(let f:=WbRobMask.cache pages in forallb (fun r=>GprPositivePins.unary f (valid_pin r) false (bus r)) (seq 0 72))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem valid d st r: observed d st -> (r<72)%nat ->
 (flag st (id (valid_pin r))=true <-> exists j,(j<8)%nat /\ live st r j=true).
Proof.
 intros H R.
 pose proof (GprPositivePins.unary_ok _ _ _ _ (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 72 0 r) ltac:(lia)))) as D.
 pose proof (fun j J=>NpcDeepJalIbAgeMatch.matched d st r j H R J) as F.
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 assert (W:forall i,(i<8)%nat -> Z.testbit (z mod 2^8) (Z.of_nat i)=live st r i).
 { intros i I. rewrite Z.mod_pow2_bits_low by lia.
   assert (A:nth_error [Z.b2z (live st r 7);Z.b2z (live st r 6);Z.b2z (live st r 5);Z.b2z (live st r 4);
    Z.b2z (live st r 3);Z.b2z (live st r 2);Z.b2z (live st r 1);Z.b2z (live st r 0)] (7-i)
     =Some (Z.b2z (live st r i))).
   { do 8 (destruct i;[reflexivity|]);lia. }
   pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as Y.
   replace (0+8*1-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in Y by lia.
   rewrite Y. destruct (live st r i);reflexivity. }
 assert (Y:PhysicalGuard.read d st (id (valid_pin r)) (negb ((z mod 2^8)=?0))).
 { change (ev d st (bus r)=value 8 z) in E.
   change (drives (valid_pin r) 1 (VExprUniOp VUniOr (bus r))) in D.
   apply (Frame.compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. change (value 1 (Z.land ((Z.b2z (negb ((z mod 2^8)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb ((z mod 2^8)=?0)))).
   destruct (z mod 2^8=?0);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Y),negb_true_iff,Z.eqb_neq. split.
 - intro P. destruct (existsb (live st r) (seq 0 8)) eqn:G.
   + apply existsb_exists in G as (i&I&B). apply in_seq in I. exists i;split;[lia|assumption].
   + exfalso. apply P. apply Z.bits_inj. intro i. rewrite Z.bits_0.
     destruct (Z_lt_ge_dec i 0);[apply Z.testbit_neg_r;lia|].
     destruct (Z_lt_ge_dec i 8);[|apply Z.mod_pow2_bits_high;lia].
     rewrite <-(Z2Nat.id i ltac:(lia)),W by lia. apply not_true_is_false. intro A.
     assert (existsb (live st r) (seq 0 8)=true) by (apply existsb_exists;exists (Z.to_nat i);split;[apply in_seq;lia|assumption]). congruence.
 - intros (i&I&B) Z0. specialize (W _ I). rewrite Z0,Z.bits_0,B in W. discriminate.
Qed.
End NpcDeepJalIbAgeReduce.
