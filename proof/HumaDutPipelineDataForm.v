From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.

From Huma Require Import HumaDutNpcDeepStaTlbMask HumaDutNpcDeepStaTlbMemory
 HumaDutNpcDeepStaTlbRows HumaDutResult HumaDutCapture HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbForm HumaDutTrace HumaDutStqWrite HumaDutNpcDeepStaTlbWrite.
Module PipelineDataForm.
Import NpcDeepStaTlbMemory NpcDeepStaTlbForm NpcDeepStaTlbWrite StqWrite.
Definition run f n:=let q:=Z.of_nat n in check f q (-1) 29 20 && check f q (-2) 49 1.
Lemma verified:forallb (run (ResultCheck.cache pages)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque check.
Definition vpn st q:=word st (NpcDeepStaTlbRows.tag q+(-1)).
Definition depth st q:=word st (NpcDeepStaTlbRows.tag q+(-2)).
Lemma step init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in let next:=fst(s(S j)) in
 vpn next q=(if write st q then cut (word st 284384) 30 20 else vpn st q) /\
 depth next q=(if write st q then cut (word st 284384) 50 1 else depth st q).
Proof.
 intros L Q st next. pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T.
 unfold run in T. rewrite Z2Nat.id,andb_true_iff in T by lia. destruct T as [A B].
 split.
 - exact (transfer _ _ _ _ q (-1) 29 20 L Q ltac:(lia) ltac:(lia) ltac:(lia) (sound _ _ _ _ _ A)).
 - exact (transfer _ _ _ _ q (-2) 49 1 L Q ltac:(lia) ltac:(lia) ltac:(lia) (sound _ _ _ _ _ B)).
Qed.
End PipelineDataForm.
