From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Select ReadZero.

Import ReadZero.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutNpcDeepJalIbFire.

Import NpcDeepJalIbFire.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable.
Import NpcDeepJalIbTable.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.

Module NpcDeepJalIbAgeMatch.
Definition lookup xs j:=nth j (rev xs) nilcell.
Definition cell_at r j:=hit (lookup (route r) j).
Definition live st r j:=fire st (Z.of_nat j) && (destination st r j=?target r).
Lemma controlled d st r xs j : observed d st -> (r<72)%nat -> (List.length xs<=8)%nat ->
 NpcDeepJalIbMux.check (WbRobMask.cache NpcDeepJalIbTable.pages) xs=true ->
 NpcDeepJalIbCompare.checked r xs -> (j<List.length xs)%nat ->
 PhysicalGuard.read d st (id (hit (lookup xs j))) (live st r j).
Proof.
 intros H R. induction xs as [|c ys IH];[cbn;lia|].
 cbn [List.length NpcDeepJalIbMux.check NpcDeepJalIbCompare.checked].
 intros N T [A B] J. apply andb_true_iff in T as [X T].
 unfold lookup. cbn [rev].
 destruct (Nat.eq_dec j (List.length ys)) as [->|F].
 - rewrite app_nth2,rev_length,Nat.sub_diag by (rewrite rev_length;lia).
   change (PhysicalGuard.read d st (id (hit c)) (live st r (List.length ys))).
   pose proof (control d st H NpcDeepJalIbTable.pages (List.length ys) c ltac:(lia) X) as U.
   unfold live,cmp_expr,destination,target in *.
   destruct (Nat.ltb r 64) eqn:E.
   + apply Nat.ltb_lt in E. rewrite (decoded d st (cmp c) (pointer (List.length ys)) 6 (Z.of_nat r) _
        H ltac:(lia) A (sum d st (List.length ys) H ltac:(lia))) in U. exact U.
   + rewrite (decoded d st (cmp c) (rank_key (List.length ys)) 4 (Z.of_nat (r-64)) _
        H ltac:(lia) A (rank d st H (List.length ys) ltac:(lia))) in U. exact U.
 - rewrite app_nth1 by (rewrite rev_length;lia). destruct ys;[cbn in J,F;lia|].
   apply andb_true_iff in T as [_ T]. exact (IH ltac:(lia) T B ltac:(lia)).
Qed.
Lemma matched d st r j : observed d st -> (r<72)%nat -> (j<8)%nat ->
 good d st 1 (op (cell_at r j)) (Z.b2z (live st r j)).
Proof.
 intros H R J. destruct (NpcDeepJalIbTable.found _ R) as [L A].
 split;[destruct (live _ _ _);cbn;lia|].
 exact (controlled d st r (route r) j H R ltac:(lia) A (checked_all _ R) ltac:(lia)).
Qed.
End NpcDeepJalIbAgeMatch.
