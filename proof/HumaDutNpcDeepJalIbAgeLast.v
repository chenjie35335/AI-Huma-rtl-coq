From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus Select ReadZero.
From Huma Require Import HumaDutDest.

Import ReadZero.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit HumaDutExLoadBits.
Module NpcDeepJalIbAgeLast.
Import ExLoadBits NpcDeepJalIbAgeCommit.
Definition pin i:=Tap (Dest.row i) 147 (Some 75) 217 (42+i).
Definition lastbit i:=tap_expr 1 (pin i).
Definition group:=Select.tree 1 (lastbit 7) (lastbit 6) (lastbit 5) (lastbit 4) (lastbit 3) (lastbit 2) (lastbit 1) (lastbit 0).
Definition lane st i:=Z.testbit (word st (Dest.row i)) 75.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma pack : models d st 8 group (fun i=>lane st (Z.to_nat i)).
Proof.
 assert (F:forall i,(i<8)%nat -> Select.good d st 1 (lastbit i) (Z.b2z (lane st i))).
 { intros i I. assert (P:proper 1 (pin i)) by (do 8 (destruct i;[split;[vm_compute;auto|cbn;lia]|]);lia).
   destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
   change (0<=bitSlice (word st (Dest.row i)) 75 (75+1)<2) in R.
   change (ev d st (lastbit i)=value 1 (bitSlice (word st (Dest.row i)) 75 (75+1))) in T.
   unfold lane. rewrite <- Reclaim.extract by lia.
   destruct (Z.eq_dec (bitSlice (word st (Dest.row i)) 75 (75+1)) 1) as [A|A].
   - rewrite A in T |- *. split;[cbn;lia|exact T].
   - assert (E:bitSlice (word st (Dest.row i)) 75 (75+1)=0) by lia.
     rewrite E in T |- *. split;[cbn;lia|exact T]. }
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 exists z. split;[exact E|]. intros i I.
 assert (A:nth_error [Z.b2z (lane st 7);Z.b2z (lane st 6);Z.b2z (lane st 5);Z.b2z (lane st 4);
  Z.b2z (lane st 3);Z.b2z (lane st 2);Z.b2z (lane st 1);Z.b2z (lane st 0)] (7-Z.to_nat i)
   =Some (Z.b2z (lane st (Z.to_nat i)))).
 { assert (J:(Z.to_nat i<8)%nat) by lia. revert J. generalize (Z.to_nat i). intro n.
   do 8 (destruct n;[reflexivity|]);lia. }
 pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as W.
 replace (0+8*1-(Z.of_nat (7-Z.to_nat i)+1)*1) with i in W by lia.
 rewrite W. destruct (lane st (Z.to_nat i));reflexivity.
Qed.

Theorem release i:(i<8)%nat ->
 accepted st i=(Z.testbit (word st 58583) (Z.of_nat i) && lane st i).
Proof.
 intro I.
 pose proof (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as A.
 pose proof (drive d st H (ReadZero.L 109173 298 935) 8 (both (node 58583) group) _
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (conjunction d st 8 _ _ _ _ (from_good d st 8 (node 58583) _ A) pack) (Z.of_nat i) ltac:(lia)) as B.
 change (test (word st 109173) (Z.of_nat i)=test (word st 58583) (Z.of_nat i) && lane st (Z.to_nat (Z.of_nat i))) in B. rewrite Nat2Z.id in B. exact B.
Qed.
End Net.
End NpcDeepJalIbAgeLast.
