From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Pack Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue.
From Huma Require Import HumaDutRobDoneTally.

From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBFire.

From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepJalIbAgePop.
Definition pin i:=nth i [(L 0 0 0);(L 108948 643 575);(L 108961 644 357);(L 108975 649 121);
 (L 108986 649 759);(L 109000 650 994);(L 109010 743 185);(L 109022 744 470)] (L 0 0 0).
Definition bitop i:=match i with O=>StqFastTypeQBFire.send O|S _=>op (pin i) end.
Definition acc i:=nth i [(L 109038 643 576);(L 109044 644 358);(L 109051 649 122);(L 109058 649 760);
 (L 109066 650 995);(L 109076 743 186);(L 109079 744 471);(L 109084 745 260)] (L 0 0 0).
Definition regop i:=match i with O=>RV.lit 4 0|S n=>op (acc n) end.
Local Definition link l:=Result.P (id l) (ReadZero.page l) (idx l).
Local Definition mask:=Eval vm_compute in
 let ps:=[643;644;649;650;743;744;745]%nat in
 let zs:=map Z.of_nat ps in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O ps))).
Local Definition gate_b f j:=ResultCheck.drives_b f (link (pin (S j))) 1
 (VExprBinOp VBinLAnd (bitop j) (StqFastTypeQBFire.send (S j))).
Local Definition add_b f i:=ResultCheck.drives_b f (link (acc i)) 4
 (VExprBinOp VBinAdd (regop i) (join 4 1 (RV.lit 3 0) (bitop i))).
Local Lemma cert:(let f:=ResultCheck.cache mask in
 forallb (gate_b f) (seq 0 7) && forallb (add_b f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix j:(S j<8)%nat -> drives (pin (S j)) 1 (VExprBinOp VBinLAnd (bitop j) (StqFastTypeQBFire.send (S j))).
Proof.
 intro J. pose proof cert as H. cbv zeta in H. apply andb_prop in H as [A _].
 exact (ResultCheck.drives_ok mask (link (pin (S j))) 1 _
   (proj1 (forallb_forall _ _) A j (proj2 (in_seq 7 0 j) ltac:(lia)))).
Qed.
Lemma adder i:(i<8)%nat -> drives (acc i) 4 (VExprBinOp VBinAdd (regop i) (join 4 1 (RV.lit 3 0) (bitop i))).
Proof.
 intro I. pose proof cert as H. cbv zeta in H. apply andb_prop in H as [_ A].
 exact (ResultCheck.drives_ok mask (link (acc i)) 4 _
   (proj1 (forallb_forall _ _) A i (proj2 (in_seq 8 0 i) ltac:(lia)))).
Qed.
Definition consume st j:=StqFastTypeQBPack.lane st j && StqFastTypeQBFire.fire st.
Fixpoint accepted st j:=match j with O=>consume st O|S k=>accepted st k && consume st j end.
Definition pop st:=RobTally.tally (accepted st) 8.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma connection j:(j<8)%nat -> ev d st (bitop j)=value 1 (Z.b2z (accepted st j)).
Proof.
 induction j as [|j IH];intro J.
 - exact (StqFastTypeQBFire.sent H O J).
 - specialize (IH ltac:(lia)). pose proof (StqFastTypeQBFire.sent H (S j) J) as B.
   change (ev d st (StqFastTypeQBFire.send (S j))=value 1 (Z.b2z (consume st (S j)))) in B.
   change (PhysicalGuard.read d st (id (pin (S j))) (accepted st j && consume st (S j))).
   apply (Frame.compute _ _ H _ _ _ _ _ _ (prefix j J)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite IH,B.
   destruct (accepted st j),(consume st (S j));reflexivity.
Qed.
Lemma count j:(j<=8)%nat -> good d st 4 (regop j) (RobTally.tally (accepted st) j).
Proof.
 induction j as [|j IH];intro J;[split;[cbn;lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A]. pose proof (connection j ltac:(lia)) as B.
 pose proof (join_value d st 3 1 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl B) as Y.
 assert (V:ev d st (join 4 1 (RV.lit 3 0) (bitop j))=value 4 (Z.b2z (accepted st j))).
 { destruct (accepted st j);exact Y. }
 assert (P:0<=RobTally.tally (accepted st) (S j)<2^4) by (pose proof (RobTally.range (accepted st) (S j));lia).
 split;[exact P|]. apply (Frame.compute _ _ H _ _ _ _ _ _ (adder j ltac:(lia))). apply Pack.resize_same;[lia|exact P|].
 unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 change (Sret (HMapBits (szBAdd (Build_SZ (RobTally.tally (accepted st) j) 4 false)
    (Build_SZ (Z.b2z (accepted st j)) 4 false))) = value 4 (RobTally.tally (accepted st) (S j))).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.b2z (accepted st j)) (2^4) ltac:(destruct (accepted st j);cbn;lia)). reflexivity.
Qed.
Lemma amount:good d st 4 (node 109084) (pop st).
Proof. exact (count 8 ltac:(lia)). Qed.
Lemma fits : 0<=pop st<=size st+push st.
Proof.
 pose proof (RobTally.range (accepted st) 8) as A. unfold pop. split;[lia|].
 pose proof (proj1 (regSize _ _ H)) as B. pose proof (NpcDeepJalIbAgePush.range st) as C.
 destruct (Z_le_gt_dec (RobTally.tally (accepted st) 8) (size st + push st));[lia|].
 destruct (RobEnqueue.onto (accepted st) 8 (size st + push st) ltac:(lia)) as (i&I&X&Y).
 assert (E:StqFastTypeQBPack.lane st i=true).
 { destruct i;cbn [accepted consume] in X;unfold consume in X;rewrite !andb_true_iff in X;tauto. }
 pose proof (room _ _ H i I E) as R. unfold real in R.
 pose proof (RobTally.range (accepted st) i). destruct (NpcDeepJalIbQueue.bypass st);lia.
Qed.
End Net.
End NpcDeepJalIbAgePop.
