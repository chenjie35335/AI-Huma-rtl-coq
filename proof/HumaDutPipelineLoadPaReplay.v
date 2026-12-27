From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutExLoadPort.
From Huma Require Import HumaDutExLoadMeta HumaDutPipelineLoadPaSource HumaDutPipelineL1Slots.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck HumaDutExLoadArray.
Module PipelineLoadPaReplay.
Import NpcBankCheck.
Import ExLoadPort.
Definition rp u:= match u with
 | 4%nat=> Port (L 247225 856 715) (L 95814 12 1322) (L 95815 51 65) (L 95816 52 0)
  (L 95817 95 399) (L 95818 104 998) (L 362326 0 164) (L 362327 0 165)
 | 5%nat=> Port (L 247226 856 716) (L 95820 12 1323) (L 95821 52 1) (L 95822 53 0)
  (L 95823 95 400) (L 95824 104 999) (L 362328 0 166) (L 362329 0 167)
 | 6%nat=> Port (L 247227 856 717) (L 95826 12 1324) (L 95827 53 1) (L 95828 54 0)
  (L 95830 95 401) (L 95831 104 1000) (L 362330 0 168) (L 362331 0 169)
 | _=> Port (L 247228 856 718) (L 95833 12 1325) (L 95834 54 1) (L 95835 55 0)
  (L 95836 95 402) (L 95837 104 1001) (L 362332 0 170) (L 362333 0 171)
 end.
Local Definition pages :=
 Eval vm_compute in map (fun n=>existsb (Nat.eqb n)
   [12;51;52;53;54;55;95;104;856]%nat) (seq 0 857).
Local Definition check f (c:ExLoadPort.port) :=
 drive f (index7 c) 7 (index_expr (id (addr c))) &&
 drive f (shifted c) 185 (ExLoadArray.port (id (index7 c))) &&
 drive f (inner c) 185 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) &&
 drive f (outer c) 185 (VExprCond (high (id (index7 c))) (op (inner c)) (op (fill2 c))) &&
 inputb (fill1 c) && inputb (fill2 c) && widthb f (addr c) 6.
Local Lemma verified : let f:=ResultCheck.cache pages in
 forallb (fun u=>check f (rp u)) (seq 4 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins u:(4<=u<8)%nat -> ExLoadMeta.wired (rp u) /\ atwidth (addr (rp u)) 6 /\
 id (addr (rp u))=PipelineL1Slots.packet u /\ id (outer (rp u))=PipelineLoadPaSource.lane u.
Proof.
 intro U. pose proof verified as V. cbv zeta in V.
 pose proof (proj1 (forallb_forall _ _) V u ltac:(apply in_seq;lia)) as T.
 unfold check in T. apply andb_prop in T as [T W].
 apply andb_prop in T as [T G]. apply andb_prop in T as [T F].
 apply andb_prop in T as [T E]. apply andb_prop in T as [T D].
 apply andb_prop in T as [A C].
 assert (B:drives (allowed (rp u)) 1 (legal_index (id (index7 (rp u))))).
 { assert (u=4%nat \/ u=5%nat \/ u=6%nat \/ u=7%nat) as [->|[->|[->| ->]]] by lia;vm_compute;reflexivity. }
 split.
 - exact (conj (drive_ok _ _ _ _ A) (conj B
    (conj (drive_ok _ _ _ _ C) (conj (drive_ok _ _ _ _ D)
    (conj (drive_ok _ _ _ _ E) (conj (input_ok _ F) (input_ok _ G))))))).
 - split;[exact (width_ok _ _ _ W)|].
   assert (u=4%nat \/ u=5%nat \/ u=6%nat \/ u=7%nat) as [->|[->|[->| ->]]] by lia;split;reflexivity.
Qed.
End PipelineLoadPaReplay.
