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

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepJalIbRank.
Definition pins:=[[(L 223302 120 238);(L 223301 117 535);(L 223300 113 79);(L 223299 107 124);(L 223298 102 719);(L 223297 67 410);(L 223296 16 651);(L 223295 0 485)];
[(L 108266 190 120);(L 108262 167 106);(L 108256 162 383);(L 108246 161 456);(L 108240 160 404);(L 108232 157 294);(L 108226 156 309);(L 108220 133 557)];
[(L 108371 357 430);(L 108366 357 6);(L 108362 355 601);(L 108352 355 5);(L 108345 351 5);(L 108337 348 6);(L 108331 345 7);(L 108325 133 558)];
[(L 108475 357 432);(L 108469 357 8);(L 108466 355 603);(L 108457 355 7);(L 108447 351 7);(L 108441 348 8);(L 108434 345 8);(L 108428 133 559)];
[(L 108580 357 433);(L 108574 357 9);(L 108570 355 604);(L 108563 355 8);(L 108553 351 8);(L 108547 348 9);(L 108540 345 9);(L 108534 133 560)];
[(L 108684 357 434);(L 108677 357 10);(L 108672 355 605);(L 108668 355 9);(L 108658 351 9);(L 108652 348 10);(L 108643 345 10);(L 108637 133 561)];
[(L 108790 357 435);(L 108783 357 11);(L 108777 355 606);(L 108774 355 10);(L 108764 351 10);(L 108755 348 11);(L 108749 345 11);(L 108742 133 562)];
[(L 108895 357 436);(L 108886 357 12);(L 108880 355 607);(L 108877 355 11);(L 108869 351 11);(L 108859 348 12);(L 108853 345 12);(L 108846 133 563)]
].
Definition list_at i:=nth i pins [].
Definition src (xs:list link):=match xs with []=>RV.lit 4 0|a::_=>op a end.
Definition rank_key i:=hd (L 0 0 0) (list_at i).
Definition on st j:=flag st (lane (Z.of_nat j)).
Definition count st i:=RobTally.tally (on st) i.
Definition amt st i j:=RobTally.tally (fun n=>if Nat.ltb n i then on st n else false) j.
Definition term i j:=if Nat.ltb j i then join 4 1 (RV.lit 3 0) (node (lane (Z.of_nat j))) else RV.lit 4 0.
Fixpoint chain i xs:=match xs with
 | [] => True
 | a::ys=>drives a 4 (VExprBinOp VBinAdd (src ys) (term i (List.length ys))) /\ chain i ys end.
Local Definition mask := Eval vm_compute in
 let xs:=[0;16;67;102;107;113;117;120;133;156;157;160;161;162;167;190;345;348;351;355;357]%nat in let zs:=map Z.of_nat xs in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O xs))).
Local Fixpoint test f i xs:=match xs with
 | []=>true
 | a::ys=>ResultCheck.drives_b f (Result.P (id a) (ReadZero.page a) (idx a)) 4
    (VExprBinOp VBinAdd (src ys) (term i (List.length ys))) && test f i ys end.
Local Lemma test_ok i xs : test (ResultCheck.cache mask) i xs=true -> chain i xs.
Proof.
 induction xs as [|a xs IH];cbn [test chain];[auto|].
 intro H. apply andb_prop in H as [A B]. exact (conj (ResultCheck.drives_ok _ _ _ _ A) (IH B)).
Qed.
Local Lemma pins_ok : (let f:=ResultCheck.cache mask in
 forallb (fun i=>test f i (list_at i)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked i:(i<8)%nat -> chain i (list_at i) /\ List.length (list_at i)=8%nat /\ src (list_at i)=op (rank_key i).
Proof.
 intro I. split.
 - apply test_ok. pose proof pins_ok as H. cbv zeta in H.
   exact (proj1 (forallb_forall _ _) H i (proj2 (in_seq 8 0 i) ltac:(lia))).
 - do 8 (destruct i;[split;reflexivity|]);lia.
Qed.
Lemma valid_cell d st j: observed d st -> (j<8)%nat -> PhysicalGuard.read d st (lane (Z.of_nat j)) (on st j).
Proof.
 intros H J. destruct (NpcDeepJalIqHeld.found (Z.of_nat j) ltac:(lia)) as (W&_).
 exact (tap_bit _ _ H _ _ _ (width_of _ _ _ W)).
Qed.
Lemma rank_eq st i: (i<8)%nat -> amt st i 8=count st i.
Proof.
 intro I. do 8 (destruct i;[unfold amt,count;cbn [RobTally.tally Nat.ltb Nat.leb];repeat rewrite Z.add_0_r;reflexivity|]);lia.
Qed.
Lemma strict st i j:(i<j)%nat -> on st i=true -> count st i<count st j.
Proof.
 intros N E. unfold count. induction j as [|j IH];[lia|].
 cbn [RobTally.tally]. destruct (Nat.eq_dec i j) as [<-|B];[rewrite E;cbn;lia|].
 specialize (IH ltac:(lia)). destruct (on st j);cbn;lia.
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma add a l j i: (j<8)%nat -> drives l 4 (VExprBinOp VBinAdd a (term i j)) ->
 good d st 4 a (amt st i j) -> good d st 4 (op l) (amt st i (S j)).
Proof.
 intros J T [X A]. unfold amt in *.
 set (f:=fun n=>if Nat.ltb n i then on st n else false) in *.
 assert (V:ev d st (term i j)=value 4 (Z.b2z (f j))).
 { unfold term,f. destruct (Nat.ltb j i);[|reflexivity].
   pose proof (valid_cell _ _ _ H J) as Y.
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in Y. rewrite Y. destruct (on st j);reflexivity. }
 assert (B:0<=RobTally.tally f (S j)<2^4) by (pose proof (RobTally.range f (S j));lia).
 split;[exact B|]. apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact B|].
 unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 change (Sret (HMapBits (szBAdd (Build_SZ (RobTally.tally f j) 4 false)
    (Build_SZ (Z.b2z (f j)) 4 false))) = value 4 (RobTally.tally f (S j))).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.b2z (f j)) (2^4) ltac:(destruct (f j);cbn;lia)). reflexivity.
Qed.
Lemma sums i xs:(List.length xs<=8)%nat -> chain i xs ->
 good d st 4 (src xs) (amt st i (List.length xs)).
Proof.
 induction xs as [|a xs IH];[intros;split;[cbn;lia|reflexivity]|].
 cbn [List.length chain]. intros N [X Y]. exact (add _ _ (List.length xs) i ltac:(lia) X (IH ltac:(lia) Y)).
Qed.
Lemma rank i:(i<8)%nat -> good d st 4 (op (rank_key i)) (count st i).
Proof.
 intro I. destruct (checked _ I) as (D&A&B).
 pose proof (sums i (list_at i) ltac:(lia) D) as W. now rewrite A,B,rank_eq in W.
Qed.
End Net.
End NpcDeepJalIbRank.
