From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutResultGraph HumaDutResultCommon HumaDutWbBase.
Import Result Graph.
Module ResultPath.
Definition payload st v :=
  match v with
  | Normal t => pick st 32 t
  | Narrow n t => pick st n t
  | Extend n h t => parts (pick st (32-n) h) (pick st n t) (32-n) n
  | Wide p => word st (id p) mod 2^32
  end.
Definition step_at st s (xs:list (option datum)) :=
  match cmd s with
  | Hold => None
  | Promote n => nth n xs None
  | Write v _ => Some v
  | Branch g m n => if flag st (id g) then nth m xs None else nth n xs None
  end.
Fixpoint run st xs :=
  match xs with
  | [] => []
  | s::ss => let t := run st ss in step_at st s t :: t
  end.
Definition chosen st := nth 0 (run st program) None.
Definition result_value st o := match o with None => 0 | Some v => payload st v end.
Definition destination st (o:option datum) := match o with None => 0 | Some _ => word st 225341 end.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma low_payload v : valid v -> G 32 (lowExpr v) (payload st v).
Proof.
  destruct v as [t|n t|n h t|p]; intro T.
  - exact (good_tap _ _ H 32 t ltac:(lia) T).
  - destruct T as [N T]. exact (widen _ _ 32 n _ _ ltac:(lia) ltac:(lia) (good_tap _ _ H n t ltac:(lia) T)).
  - destruct T as [N [U T]].
    pose proof (LoadAddress.combine d st (32-n) n _ _ _ _ ltac:(lia) ltac:(lia)
      (good_tap _ _ H (32-n) h ltac:(lia) U) (good_tap _ _ H n t ltac:(lia) T)) as Y.
    replace (32-n+n) with 32 in Y by lia. exact Y.
  - exact (narrow _ _ H _ T).
Qed.
Definition denotes s o :=
  G 5 (left s) (destination st o) /\
  exists y, G (width s) (right s) y /\
    (destination st o <> 0 -> y mod 2^32 = result_value st o).
Definition invariant xs := forall n, (n<List.length xs)%nat ->
  denotes (get n xs) (nth n (run st xs) None).
Lemma advance xs s : common xs s -> invariant xs -> denotes s (step_at st s (run st xs)).
Proof.
  destruct s as [w p q [|n|v n|g m n]]; cbn [common cmd width address data];
    intros [W S] F; unfold oneOf in W;cbn [cmd width address data] in W,S;
    unfold denotes; cbn [left right width address data cmd step_at].
  - split;[apply zero;lia|]. exists 0. split;[apply zero;lia|]. reflexivity.
  - destruct S as [N [D [-> [U V]]]]. destruct (F _ N) as [A [b [B0 E]]].
    rewrite D,V in B0. rewrite <- U in A. split; [exact A|]. exists b. split;[|exact E].
    exact (widen _ _ 63 32 _ _ ltac:(lia) ltac:(lia) B0).
  - destruct S as (N & D & Q & P0 & M).
    destruct (F _ N) as [A [b [B0 E]]]. rewrite D in B0.
    destruct (correct _ _ H v w Q W) as [x [X1 [_ X2]]].
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (nonzero _ _ H) X1 B0) as K.
    split.
    + unfold refpin. rewrite P0. exact (pin_ok d st H (P 225341 406 658) 5 ltac:(lia) ltac:(vm_compute;auto)).
    + eexists. split;[exact K|]. cbn [destination result_value].
      intro R. rewrite (proj2 (Z.eqb_neq _ _) R).
      pose proof (proj2 (low_payload _ Q)) as Y. rewrite Y in X2. now injection X2 as ->.
  - destruct S as (M & N & D & U & A & X & Y).
    destruct (F _ M) as [P1 [b [Q1 R1]]].
    destruct (F _ N) as [P2 [f [Q2 R2]]].
    rewrite D in Q1. rewrite U in Q2.
    pose proof (tap_bit _ _ H _ _ _ A) as Bit.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ X ltac:(lia) Bit P1 P2) as E.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia) Bit Q1 Q2) as J.
    destruct (flag st (id g)); [exact (conj E (ex_intro _ b (conj J R1)))|exact (conj E (ex_intro _ f (conj J R2)))].
Qed.
Lemma sound xs : shared xs -> invariant xs.
Proof.
  induction xs as [|s xs IH];intros S n N;[inversion N|].
  destruct S as [P Q]. destruct n;[exact (advance _ _ P (IH Q))|apply (IH Q n);cbn in N;lia].
Qed.
End Run.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let v := chosen st in
  DutTrace.signal st 100712 5 (destination st v) /\
  exists y, DutTrace.signal st 99998 63 y /\
     (destination st v <> 0 -> y mod 2^32 = result_value st v).
Proof.
  intros L st v. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (sound _ _ H program (proj1 program_checked) 0%nat ltac:(cbn [program List.length];lia))
    as [[A E] [y [[B F] R]]].
  destruct (proj2 program_checked) as [W [X Y]].
  rewrite X in E. rewrite W in B. rewrite W,Y in F.
  split;[exact (conj A (WbBase.observed_pin _ _ _ _ _ E))|].
  exists y. exact (conj (conj B (WbBase.observed_pin _ _ _ _ _ F)) R).
Qed.
End ResultPath.
Print Assumptions ResultPath.on_trace.
