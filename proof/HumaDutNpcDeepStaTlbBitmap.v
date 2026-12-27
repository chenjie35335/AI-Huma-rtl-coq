From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutMatchFtqLogic HumaDutPack.

From Huma Require Import HumaDutNpcDeepStaTlbMemory HumaDutPtwNextDMask HumaNative.

From Huma Require Import HumaDutNpcDeepLdMask.

Module NpcDeepStaTlbBitmap.
Import Select MatchFtqBus.
Definition bitmap st:=word st 236228.
Definition present st q:=Z.testbit (bitmap st) q.
Definition set st:=if NpcDeepStaTlbMemory.enabled st then Z.lor (bitmap st) (word st 90019) else bitmap st.
Definition fence:=Tap 89888 12 (Some 9) 297 954.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma posted q:0<=q<64 -> Z.testbit (word st 90019) q=(q=?PtwDMask.tail st).
Proof.
 intro Q. pose proof (NpcDeepLdMask.shifted _ _ H (L 90019 11 73) (L 236229 849 257)
    (proj1 PtwDMask.cert) ltac:(vm_compute;reflexivity)) as T.
 change (word st 90019=Z.shiftl 1 (PtwDMask.tail st)) in T.
 rewrite T,Z.shiftl_spec by lia.
 destruct (q=?PtwDMask.tail st) eqn:Y.
 - apply Z.eqb_eq in Y. rewrite Y,Z.sub_diag. reflexivity.
 - apply Z.eqb_neq in Y. destruct (q-PtwDMask.tail st) eqn:E;[lia|destruct p;reflexivity|reflexivity].
Qed.
Lemma changed:good d st 64 (node 295597) (set st).
Proof.
 pose proof (PhysicalPc.get _ _ H 236228 64 849 256 ltac:(vm_compute;auto)) as A.
 pose proof (PhysicalPc.get _ _ H 90019 64 11 73 ltac:(vm_compute;auto)) as B.
 pose proof (wiring d st H 232043 64 42 287 (VExprBinOp VBinBOr (node 236228) (node 90019)) _
  ltac:(vm_compute;reflexivity) ltac:(lia) (set_bits d st 64 ltac:(lia) (node 236228) (node 90019) _ _ A B)) as C.
 exact (mux d st H 295597 807 437 64 90018 (node 232043) (node 236228) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 90018 807 400 ltac:(vm_compute;auto)) C A).
Qed.
Hypothesis U:routed d st.
Lemma gate:word st 295600=if pick st 1 fence=?1 then 0 else set st.
Proof.
 destruct (good_tap _ _ H 1 fence ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [V E].
 destruct (U 371237 3%nat 2065%nat ltac:(vm_compute;reflexivity)) as [z Z0].
 destruct changed as [R S].
 assert (T:good d st 64 (node 295598) (set st) \/ pick st 1 fence=1).
 { destruct (Z.eq_dec (pick st 1 fence) 1) as [D|D];[right;exact D|]. left.
   split;[exact R|]. apply (compute d st H 295598 64 808 78 (VExprCond (tap_expr 1 fence) (node 371237) (node 295597)) _ ltac:(vm_compute;reflexivity)).
   apply Pack.resize_same;[lia|exact R|]. unfold ev,node in E,S|-*. cbn [evalExpr] in S|-*. unfold rd in Z0.
   change (0<=pick st 1 fence<2) in V. replace (pick st 1 fence) with 0 in E by lia. rewrite E,Z0,S. reflexivity. }
 pose proof (PhysicalPc.get _ _ H 295598 64 808 78 ltac:(vm_compute;auto)) as B.
 assert (D:word st 295600=if pick st 1 fence=?1 then 0 else word st 295598).
 { apply (same d st 295600 64). split.
   - destruct (_=?_);[lia|exact (proj1 B)].
   - apply (compute d st H 295600 64 808 236 (VExprCond (tap_expr 1 fence) (RV.lit 64 0) (node 295598)) _ ltac:(vm_compute;reflexivity)).
     change (good d st 64 (node 295598) (word st 295598)) in B. destruct B as [X W]. apply Pack.resize_same;[lia|destruct (_=?_);lia|].
     unfold ev,node in E,W|-*. cbn [evalExpr] in W|-*. rewrite E,W.
     change (0<=pick st 1 fence<2) in V. destruct (bool1 _ V) as [b Y]. rewrite Y. destruct b;reflexivity. }
 rewrite D. destruct T as [A|A];[rewrite (same _ _ _ _ _ A)|rewrite A,Z.eqb_refl];reflexivity.
Qed.
End Circuit.
End NpcDeepStaTlbBitmap.
