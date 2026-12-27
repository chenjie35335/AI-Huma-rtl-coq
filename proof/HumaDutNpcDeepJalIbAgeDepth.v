From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutReadRoute HumaDutNpcNextCond.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue.

From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix.

From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutReadTree.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepJalIbAgeDepth.
Definition size st:=word st 249677.
Definition real st:=if NpcDeepJalIbQueue.bypass st then push st else size st.
Definition low i:=nth i [(L 125083 13 404);(L 125113 13 405);(L 125178 13 406);(L 125234 13 407);
 (L 125267 13 408);(L 125297 13 409);(L 125359 13 410);(L 125417 13 411)] (L 0 0 0).
Local Definition link l:=Result.P (id l) (ReadZero.page l) (idx l).
Local Definition mask:=Eval vm_compute in
 let ps:=[13;374;375;378]%nat in
 let zs:=map Z.of_nat ps in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O ps))).
Local Definition test f i:=
 ResultCheck.atw_b f (link (bpin i)) 1 &&
 ResultCheck.drives_b f (link (low i)) 1 (VExprBinOp VBinGt (node 249677) (RV.lit 7 (Z.of_nat i))) &&
 ResultCheck.drives_b f (link (StqFastTypeQBPack.entry i)) 1 (VExprCond (node 127735) (op (bpin i)) (op (low i))).
Local Lemma cert:(let f:=ResultCheck.cache mask in forallb (test f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i:(i<8)%nat ->
 atwidth (bpin i) 1 /\ drives (low i) 1 (VExprBinOp VBinGt (node 249677) (RV.lit 7 (Z.of_nat i))) /\
 drives (StqFastTypeQBPack.entry i) 1 (VExprCond (node 127735) (op (bpin i)) (op (low i))).
Proof.
 intro I. pose proof cert as H. cbv zeta in H.
 pose proof (proj1 (forallb_forall _ _) H i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 unfold test in C. apply andb_prop in C as [C D]. apply andb_prop in C as [A B].
 exact (conj (ResultCheck.atw_ok _ _ _ A)
  (conj (ResultCheck.drives_ok _ _ _ _ B) (ResultCheck.drives_ok _ _ _ _ D))).
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma regSize : good d st 7 (node 249677) (size st).
Proof. exact (PhysicalPc.get _ _ H 249677 7 858 134 ltac:(vm_compute;auto)). Qed.
Lemma empty:NpcDeepJalIbQueue.bypass st=(size st=?0).
Proof.
 exact (ReadRoute.bit_value _ _ _ _ (NpcNextCond.iszero d st H 127735 13 412 249677 7 _ ltac:(vm_compute;reflexivity) regSize)).
Qed.
Lemma below i:(i<8)%nat -> PhysicalGuard.read d st (id (low i)) (Z.gtb (size st) (Z.of_nat i)).
Proof.
 intro I. destruct (pins _ I) as (_&R&_). apply (Frame.compute _ _ H _ _ _ _ _ _ R).
 destruct regSize as [V A]. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
 change (value 1 (Z.land ((Z.b2z (Z.gtb (size st mod 2^7) (Z.of_nat i mod 2^7)) mod 2) mod 2) 1) =
          value 1 (Z.b2z (Z.gtb (size st) (Z.of_nat i)))).
 rewrite (Z.mod_small _ _ V), (Z.mod_small (Z.of_nat i) (2^7) ltac:(lia)).
 destruct (Z.gtb _ _); reflexivity.
Qed.
Lemma room i:(i<8)%nat -> StqFastTypeQBPack.lane st i=true -> Z.of_nat i<real st.
Proof.
 intro I. destruct (pins _ I) as (C&_&D). destruct (StqFastTypeQBPack.links _ I) as [E [N A]].
 destruct (StqFastTypeQBPrefix.muxes _ I) as [Z _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ N (tap_bit _ _ H _ _ _ Z)) as V.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ E) V) as B.
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ _ _ D
  (tap_bit _ _ H 127735 13 412 ltac:(vm_compute;auto))
  (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H _ _ _ C))
  (ReadTree.good_bit _ _ _ _ (below i I))) as S.
 unfold StqFastTypeQBPack.lane. rewrite (ReadRoute.bit_value _ _ _ _ B),andb_true_iff,(ReadRoute.bit_value _ _ _ _ S).
 intros [Q _]. unfold real,NpcDeepJalIbQueue.bypass.
 destruct (flag st 127735);[exact (bypass _ _ _ H I Q)|apply Z.gtb_lt;exact Q].
Qed.
End Net.
End NpcDeepJalIbAgeDepth.
