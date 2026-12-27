(* Native two-state execution of tlb_mmu_pkg::perm_ok, called on both
   translation hits and fresh page walk responses. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaPtw.Access Require Import Verification.
Import ListNotations SZNotations SignalIds.
Open Scope Z_scope.

Definition boolv b := #{Z.b2z b,1,false}.
Definition code z := #{z,2,false}.
Definition stim_args p acc priv s m : list (vid * Value) :=
  [(perm,HMapBits #{p,8,false}); (access_type,HMapBits (code acc));
   (eff_priv,HMapBits (code priv)); (sum,HMapBits (boolv s)); (mxr,HMapBits (boolv m))].
Definition outs q denied : list (vid * Value) :=
  [(r,HMapBits (boolv (Z.testbit q 1))); (w,HMapBits (boolv (Z.testbit q 2)));
   (x,HMapBits (boolv (Z.testbit q 3))); (u,HMapBits (boolv (Z.testbit q 4)));
   (a,HMapBits (boolv (Z.testbit q 6))); (d,HMapBits (boolv (Z.testbit q 7)));
   (SignalIds.fail,HMapBits denied); (allow,HMapBits (szUNot denied))].
Definition snapshot p acc priv s m q denied : IFF :=
  (HMapStr (stim_args p acc priv s m ++ outs q denied), HMapEmpty).

Definition check_raw q acc priv s m :=
  let field := fun i => boolv (Z.testbit q i) in
  let is_access := fun i => szBEq (code acc) (code i) in
  let mode := fun i => szBEq (code priv) (code i) in
  let fetch := szBLAnd (is_access 0) (szUNot (field 3)) in
  let load := szBLAnd (szBLAnd (is_access 1) (szUNot (field 1)))
                      (szUNot (szBLAnd (boolv m) (field 3))) in
  let store := szBLAnd (is_access 2) (szUNot (field 2)) in
  let user := szBLAnd (mode 0) (szUNot (field 4)) in
  let super := szBLAnd (szBLAnd (mode 1) (field 4))
                       (szBLOr (is_access 0) (szUNot (boolv s))) in
  let clean := szBLAnd (is_access 2) (szUNot (field 7)) in
  szBLOr (szBLOr (szBLOr (szBLOr (szBLOr (szBLOr fetch load) store) user) super)
         (szUNot (field 6))) clean.

Definition start p acc priv s m := HMapStr (stim_args p acc priv s m).
Definition actual p acc priv s m :=
  snapshot p acc priv s m p (check_raw p acc priv s m).
Definition begin_pass (again:bool) p acc priv s m :=
  if again then actual p acc priv s m else (start p acc priv s m,HMapEmpty).
Lemma native_permission_pass again p acc priv s m : 0 <= p < 2^8 ->
  generated_evaluator (begin_pass again p acc priv s m) = Sret (actual p acc priv s m).
Proof.
  intro Hp. transitivity (@Sret IFF TrsFail (snapshot p acc priv s m (p mod 2^8)
    (check_raw (p mod 2^8) acc priv s m))).
  - destruct again; reflexivity.
  - now rewrite Z.mod_small by assumption.
Qed.

Inductive Access := Fetch | LoadData | StoreData.
Inductive Mode := User | Supervisor.
Definition access_code op := match op with Fetch => 0 | LoadData => 1 | StoreData => 2 end.
Definition mode_code mode := match mode with User => 0 | Supervisor => 1 end.

(* Effective M-mode bypasses the translation path. SUM only affects S-mode
   data accesses. Hardware does not update leaf A/D bits (Svade behavior). *)
Definition permitted p op mode s m :=
  let permission :=
    match op with
    | Fetch => Z.testbit p 3
    | LoadData => Z.testbit p 1 || (m && Z.testbit p 3)
    | StoreData => Z.testbit p 2 && Z.testbit p 7
    end in
  let domain :=
    match mode with
    | User => Z.testbit p 4
    | Supervisor => negb (Z.testbit p 4) || match op with Fetch => false | _ => s end
    end in
  Z.testbit p 6 && domain && permission.

Lemma andv b c : szBLAnd (boolv b) (boolv c) = boolv (b && c).
Proof. destruct b,c; reflexivity. Qed.
Lemma orv b c : szBLOr (boolv b) (boolv c) = boolv (b || c).
Proof. destruct b,c; reflexivity. Qed.
Lemma notv b : szUNot (boolv b) = boolv (negb b).
Proof. destruct b; reflexivity. Qed.
Lemma eqv i j : szBEq (code i) (code j) = boolv ((i mod 4) =? (j mod 4)).
Proof. reflexivity. Qed.

From Coq Require Import btauto.Btauto.
Lemma check_access p op mode s m :
  check_raw p (access_code op) (mode_code mode) s m = boolv (negb (permitted p op mode s m)).
Proof.
  unfold check_raw. repeat first [rewrite eqv | rewrite andv | rewrite orv | rewrite notv].
  f_equal. destruct op, mode; unfold permitted; cbn; btauto.
Qed.

Definition request p op mode s m := start p (access_code op) (mode_code mode) s m.
Definition response p op mode s m := actual p (access_code op) (mode_code mode) s m.
Lemma response_defined p op mode s m : 0 <= p < 2^8 ->
  generated_defined generated_signal_fields (fst (response p op mode s m)).
Proof.
  intros Hp id wid Hin. unfold response, actual. rewrite check_access.
  cbn [generated_signal_fields In] in Hin.
  repeat (destruct Hin as [Hin|Hin]; [inversion Hin; subst id wid|]); try contradiction.
  all: eexists; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
  all: try rewrite notv.
  all: first [exact Hp | change (0 <= access_code op < 2^2); destruct op; cbn; lia |
              change (0 <= mode_code mode < 2^2); destruct mode; cbn; lia |
              match goal with |- 0 <= zof (boolv ?b) < _ => destruct b; cbn; lia end].
Qed.

Theorem permission_cycle_exact p op mode s m snap : 0 <= p < 2^8 ->
  (generated_cycle (request p op mode s m) HMapEmpty snap <->
   snap = response p op mode s m).
Proof.
  intro Hp.
  pose proof (native_permission_pass false p (access_code op) (mode_code mode) s m Hp) as first.
  pose proof (native_permission_pass true p (access_code op) (mode_code mode) s m Hp) as stable.
  set (init := (request p op mode s m, HMapEmpty)).
  set (finish := response p op mode s m).
  change (generated_evaluator init = Sret finish) in first.
  change (generated_evaluator finish = Sret finish) in stable.
  change (LFP init generated_evaluator snap /\ generated_defined generated_signal_fields (fst snap)
          <-> snap = finish).
  split.
  - intros [[steps fixed] _].
    assert (H : snap = init \/ snap = finish).
    { clear fixed. induction steps as [|prev next _ IH Hnext].
      - now left.
      - right. destruct IH as [-> | ->]; congruence. }
    destruct H as [-> | ->]; congruence.
  - intros ->. split; [split | now apply response_defined].
    + eapply chain_step; [apply chain_bottom|exact first].
    + exact stable.
Qed.

Theorem sv32_permission_refinement p op mode s m : 0 <= p < 2^8 ->
  exists snap, generated_cycle (request p op mode s m) HMapEmpty snap /\
    sfind allow (fst snap) = Sret (HMapBits (boolv (permitted p op mode s m))).
Proof.
  intro Hp. exists (response p op mode s m). split.
  - now apply permission_cycle_exact.
  - unfold response, actual, snapshot, outs. rewrite check_access, notv, negb_involutive. reflexivity.
Qed.

(* Export this module's identifier type together with its observation. *)
Definition access_event p op mode s m allowed :=
  exists snap, generated_cycle (request p op mode s m) HMapEmpty snap /\
               sfind allow (fst snap) = Sret (HMapBits (boolv allowed)).
