From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutRs2Bank.
Module Rs1Bank.
Import ReadZero Bus Select LoadLogic Rs2Bank.
Record lane:=Lane { row:entry; first_cmp:link; first_value:link }.
Definition head xs:=match xs with []=> RV.lit 32 0 | r::_=>op (selected (row r)) end.
Definition wired l n prev :=
 let r:=row l in
 0<n<32 /\
 drives (first_cmp l) 1 (equal n 104672) /\
 drives (first_value l) 32 (choice (id (first_cmp l)) (node 104712) (RV.lit 32 0)) /\
 drives (old r) 32 (choice 100671 (op (first_value l)) (RV.lit 32 0)) /\
 drives (compare_dut r) 1 (equal n 104682) /\
 drives (forwarded r) 32 (choice (id (compare_dut r)) (node 104732) (op (old r))) /\
 drives (updated r) 32 (choice 100689 (op (forwarded r)) (op (old r))) /\
 drives (compare_ref r) 1 (equal n 210259) /\
 drives (selected r) 32 (choice (id (compare_ref r)) (op (updated r)) prev).
Fixpoint chain xs:=match xs with
 | []=>True | r::ys=>wired r (Z.of_nat (List.length xs)) (head ys) /\ chain ys end.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Variables a data b other:Z.
Variable use2:bool.
Hypotheses (Range:0<=a<32) (R2:0<=b<32)
 (Addr:rd d st 104672=value 5 a) (Addr2:rd d st 104682=value 5 b)
 (Ref:rd d st 210259=value 5 a)
 (Uses:B 100671 true) (U2:B 100689 use2)
 (Data:G (node 104712) data) (Other:G (node 104732) other)
 (Zero:a=0 -> data=0) (Same:a=b -> data=other).
Lemma advance l n prev x :
 wired l n prev -> G prev x ->
 G (op (selected (row l))) (if n =? a then data else x).
Proof.
 intros (N & C1 & F1 & O & D & X & U & R & S) T.
 assert (Z0:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
 pose proof (Rs2Bank.compare _ _ H _ _ _ _ C1 N Range Addr) as C.
 pose proof (Rs2Bank.compare _ _ H _ _ _ _ D N R2 Addr2) as C2.
 pose proof (Rs2Bank.compare _ _ H _ _ _ _ R N Range Ref) as F.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ F1 ltac:(lia) C Data Z0) as First.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ O ltac:(lia) Uses First Z0) as Old.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ X ltac:(lia) C2 Other Old) as Forward.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ U ltac:(lia) U2 Forward Old) as Updated.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ S ltac:(lia) F Updated T) as Out.
 destruct (n =? a) eqn:A;[|exact Out].
 destruct use2;[|exact Out]. destruct (n =? b) eqn:J;[|exact Out].
 apply Z.eqb_eq in A,J. rewrite (Same ltac:(lia)). exact Out.
Qed.
Lemma inject xs : chain xs ->
  G (head xs) (if a <=? Z.of_nat (List.length xs) then data else 0).
Proof.
  induction xs as [|r ys IH].
  - intro. change (G (RV.lit 32 0) (if a <=? 0 then data else 0)).
    destruct (a <=? 0) eqn:E;[apply Z.leb_le in E;rewrite Zero by lia|];split;[lia|reflexivity|lia|reflexivity].
  - intros [R C]. pose proof (advance _ _ _ _ R (IH C)) as T.
    cbn [List.length] in T |- *. rewrite Nat2Z.inj_succ in T |- *.
    replace (if a <=? Z.succ (Z.of_nat (List.length ys)) then data else 0)
      with (if Z.succ (Z.of_nat (List.length ys)) =? a then data else
        if a <=? Z.of_nat (List.length ys) then data else 0); [exact T|].
    destruct (_ =? _) eqn:E; [apply Z.eqb_eq in E|apply Z.eqb_neq in E];
      repeat match goal with |- context [if ?x <=? ?y then _ else _] =>
        let Q := fresh in destruct (x <=? y) eqn:Q; [apply Z.leb_le in Q|apply Z.leb_gt in Q] end;lia.
Qed.
End Run.
End Rs1Bank.

