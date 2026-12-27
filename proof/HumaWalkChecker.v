(* CheckerWithAction.usePTE for data and fetch. The history obligation is
   about the selected translation, not the current contents of the page
   table. A 4 MiB leaf may have been fetched for a different VPN[0]. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaRead HumaFence.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls wfind.

Record Translation := {
  requested : bool;       (* reference reaches this translation *)
  va : Z;
  satp : Z;
  witness_root : Z;       (* ptw_walk_client.root_q, truncated to 20 bits *)
  witness_vpn : Z;        (* the VPN of the original walk, before caching *)
  raw_l1 : Z
}.

(* A reference pointer must additionally have a supported PPN and no
   reserved U/A/D bits. The DUT can issue an extra read on such a fault. *)
Definition dut_descend z := Z.testbit z 0 && negb (Z.testbit z 1)
    && negb (Z.testbit z 2) && negb (Z.testbit z 3).
Definition spec_descend z := dut_descend z && (z / 2^30 =? 0)
    && negb (Z.testbit z 4 || Z.testbit z 6 || Z.testbit z 7).
Lemma descend_ok z : spec_descend z = true -> dut_descend z = true.
Proof. unfold spec_descend. rewrite !andb_true_iff. tauto. Qed.

Definition queried (t : Translation) (top : bool) :=
  requested t && (top || spec_descend (raw_l1 t)).
Definition returned (t : Translation) (top : bool) :=
  requested t && (top || dut_descend (raw_l1 t)).
Definition same_mapping t :=
  requested t = true ->
  witness_root t = satp t mod 2^20 /\
  witness_vpn t / 2^10 = va t / 2^22 /\
  (dut_descend (raw_l1 t) = true -> witness_vpn t mod 2^10 = (va t / 2^12) mod 2^10).

(* The memory bus carries the 32-bit granted address. Both concatenations
   are expressed as arithmetic, to avoid computing on symbolic bit lists. *)
Definition granted t (top : bool) :=
  if top then (witness_root t * 1024 + witness_vpn t / 2^10) * 4
  else ((raw_l1 t / 2^10 mod 2^20) * 1024 + witness_vpn t mod 2^10) * 4.
Definition reference_addr t (top : bool) :=
  if top then 4096 * (satp t mod 2^20) + 4 * (va t / 2^22)
  else 4096 * (raw_l1 t / 2^10 mod 2^20) + 4 * ((va t / 2^12) mod 2^10).

Lemma path_agrees t top :
  same_mapping t -> queried t top = true ->
  returned t top = true /\ granted t top = reference_addr t top.
Proof.
  unfold queried, returned, same_mapping, granted, reference_addr.
  intros Rel H. apply andb_true_iff in H as [Q Need].
  destruct (Rel Q) as [R [U L]]. rewrite Q. destruct top.
  - split; [reflexivity | rewrite R,U; ring].
  - cbn in Need. apply descend_ok in Need. split.
    + exact Need.
    + rewrite (L Need); ring.
Qed.

Record WalkPort := {
  gate_id : nat; ref_req : nat; ref_addr : nat; dut_ack : nat; dut_addr : nat
}.
Definition d1 := Build_WalkPort w__checkInst_T_20 w_specCore_io_tlb_Anotherread_1_valid
    w_specCore_io_tlb_Anotherread_1_addr w_io_tlb_1_valid w_io_tlb_1_addr.
Definition d0 := Build_WalkPort w__checkInst_T_28 w_specCore_io_tlb_Anotherread_2_valid
    w_specCore_io_tlb_Anotherread_2_addr w_io_tlb_2_valid w_io_tlb_2_addr.
Definition i1 := Build_WalkPort w__checkInst_T_44 w_specCore_io_tlb_Anotherread_4_valid
    w_specCore_io_tlb_Anotherread_4_addr w_io_tlb_4_valid w_io_tlb_4_addr.
Definition i0 := Build_WalkPort w__checkInst_T_52 w_specCore_io_tlb_Anotherread_5_valid
    w_specCore_io_tlb_Anotherread_5_addr w_io_tlb_5_valid w_io_tlb_5_addr.

Definition walk_pins s p t top :=
  pin s (ref_req p) = flag (queried t top) /\
  (requested t = true ->
    (pin s (dut_ack p) = flag (returned t top) /\
     (returned t top = true -> pin s (dut_addr p) = bits 32 (granted t top)))) /\
  (queried t top = true -> pin s (ref_addr p) = bits 32 (reference_addr t top)).

Definition gate_rhs p := VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid) (VExprId (ref_req p)).
Definition gate_connect s p :=
  pin s (gate_id p) = @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
    (@hmap_array_ops HumaGuard.native_vids) observer_decls fmapEmpty [] (fst (sample_state s))
    HMapEmpty (gate_rhs p).
Definition walk_settled s := forall n, (32 <= n <= 36)%nat -> fence_settled s items_8 n.
Definition walk_contract s :=
  exists (d i : Translation) (valid rst : bool),
    pin s w_io_instCommit_valid = flag valid /\ pin s w_reset = flag rst /\
    same_mapping d /\ same_mapping i /\
    walk_pins s d1 d true /\ walk_pins s d0 d false /\
    walk_pins s i1 i true /\ walk_pins s i0 i false.

Definition walk_expr p (addr : bool) : @VExpr nat :=
  if addr then VExprBinOp VBinEq (VExprId (dut_addr p)) (VExprId (ref_addr p))
  else VExprId (dut_ack p).
Definition walk_test s p (addr : bool) :=
  forall guard value,
    @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
      (@hmap_array_ops HumaGuard.native_vids) observer_decls fmapEmpty [] (fst (sample_state s))
      HMapEmpty (VExprBinOp VBinBAnd (VExprId (gate_id p)) (VExprId w__checkInst_T_4)) = Sret guard ->
    @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
      (@hmap_array_ops HumaGuard.native_vids) observer_decls fmapEmpty [] (fst (sample_state s))
      HMapEmpty (walk_expr p addr) = Sret value ->
    sz_is_zero (hbits guard) = false -> zof (hbits value) = 1.

Lemma walk_single s p t top valid en addr :
  pin s w_io_instCommit_valid = flag valid -> pin s w__checkInst_T_4 = flag en ->
  gate_connect s p -> same_mapping t -> walk_pins s p t top -> walk_test s p addr.
Proof.
  intros V E C Same (Q & D & R) g v G H On.
  unfold gate_connect, gate_rhs in C.
  cbn [evalExpr] in G,C. unfold pin in *.
  rewrite C,V,Q,E in G.
  change (band (band (flag valid) (flag (queried t top))) (flag en) = Sret g) in G.
  rewrite !band_flag in G.
  pose proof (enabled _ _ G On) as En.
  rewrite !andb_true_iff in En. destruct En as [[_ Req] _].
  destruct (path_agrees _ _ Same Req) as [A B].
  specialize (R Req). apply andb_true_iff in Req as [Use _].
  destruct (D Use) as [Ack Grant].
  destruct addr; cbn [walk_expr evalExpr] in H.
  - rewrite (Grant A), R, B in H. exact (eq_value 32 (reference_addr t top) _ H).
  - rewrite Ack, A in H. injection H as <-. reflexivity.
Qed.

Theorem walk_guarded s n :
  walk_settled s -> walk_contract s -> (2 <= n <= 9)%nat -> HumaGuarded s n.
Proof.
  intros W (d & i & valid & rst & V & R & D & I & D1 & D0 & I1 & I0) Range.
  assert (E : pin s w__checkInst_T_4 = flag (negb rst)).
  { pose proof (W 32%nat ltac:(lia)) as C.
    cbv [fence_settled fence_net items_8] in C.
    cbn [evalExpr CheckerWithAction_Circuit.sv_expr_id] in C.
    change (pin s w__checkInst_T_4 = @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops (@hmap_array_ops HumaGuard.native_vids) observer_decls fmapEmpty [] (fst (sample_state s)) HMapEmpty (VExprUniOp VUniNeg (VExprId w_reset))) in C.
    cbn [evalExpr] in C. unfold pin in C, R |- *. rewrite C, R. destruct rst; reflexivity. }
  assert (Cases : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 5%nat \/
                  n = 6%nat \/ n = 7%nat \/ n = 8%nat \/ n = 9%nat) by lia.
  destruct Cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  - exact (walk_single s d1 d true valid _ false V E (W 33%nat ltac:(lia)) D D1).
  - exact (walk_single s d1 d true valid _ true  V E (W 33%nat ltac:(lia)) D D1).
  - exact (walk_single s d0 d false valid _ false V E (W 34%nat ltac:(lia)) D D0).
  - exact (walk_single s d0 d false valid _ true  V E (W 34%nat ltac:(lia)) D D0).
  - exact (walk_single s i1 i true valid _ false V E (W 35%nat ltac:(lia)) I I1).
  - exact (walk_single s i1 i true valid _ true  V E (W 35%nat ltac:(lia)) I I1).
  - exact (walk_single s i0 i false valid _ false V E (W 36%nat ltac:(lia)) I I0).
  - exact (walk_single s i0 i false valid _ true  V E (W 36%nat ltac:(lia)) I I0).
Qed.
