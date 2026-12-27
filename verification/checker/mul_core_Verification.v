From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.


Require Export mul_core_Circuit.

(* Prepared SV embedded with VerilRocq notation; explicit SV masks preserve arithmetic truncation. *)
Definition sv_expr_id := @VExprId nat.
Local Coercion sv_expr_id : nat >-> VExpr.
Local Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Local Notation "'mul_core'" := (0%nat) (in custom ce_top at level 0).
Local Notation "'func3'" := (0%nat) (in custom ce_expr at level 0).
Local Notation "'is_word'" := (1%nat) (in custom ce_expr at level 0).
Local Notation "'src1_rdata'" := (2%nat) (in custom ce_expr at level 0).
Local Notation "'src1_rdata' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 2%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'src1_rdata' [ index ]" := (VExprPriSelect (VExprId 2%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).
Local Notation "'src2_rdata'" := (3%nat) (in custom ce_expr at level 0).
Local Notation "'src2_rdata' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 3%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'src2_rdata' [ index ]" := (VExprPriSelect (VExprId 3%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).
Local Notation "'result'" := (4%nat) (in custom ce_expr at level 0).
Local Notation "'a_signed'" := (5%nat) (in custom ce_expr at level 0).
Local Notation "'b_signed'" := (6%nat) (in custom ce_expr at level 0).
Local Notation "'a_ext'" := (7%nat) (in custom ce_expr at level 0).
Local Notation "'b_ext'" := (8%nat) (in custom ce_expr at level 0).
Local Notation "'prod'" := (9%nat) (in custom ce_expr at level 0).
Local Notation "'prod' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 9%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'prod' [ index ]" := (VExprPriSelect (VExprId 9%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).


Definition generated_decls := declsVModuleDecl generated_module.

Definition generated_inputs := fst (getIOIds generated_module).

Definition generated_outputs := snd (getIOIds generated_module).

Definition generated_registers : list nat := [].

Fixpoint state_keys_unique (fields : list (nat * State)) : bool :=
  match fields with
  | [] => true
  | (id, _) :: rest => negb (existsb (fun entry => Nat.eqb id (fst entry)) rest) && state_keys_unique rest
  end.
Definition module_state_shape (state : State) : bool :=
  match state with HMapEmpty => true | HMapStr fields => state_keys_unique fields | _ => false end.
Fixpoint array_keys_unique (fields : list (Z * State)) : bool :=
  match fields with
  | [] => true
  | (id, _) :: rest => negb (existsb (fun entry => Z.eqb id (fst entry)) rest) && array_keys_unique rest
  end.

Inductive SignalShape :=
| ScalarSignal (id : nat) (width : Z)
| ArraySignal (id : nat) (width low : Z) (count : nat).

Definition bits_defined (partial : bool) (width : Z) (value : trsOk State) : bool :=
  match value with
  | Sret (HMapBits b) =>
      (szof b =? width) && Bool.eqb (snof b) false &&
      (0 <=? zof b) && (zof b <? 2 ^ width)
  | Fail _ => partial
  | _ => false
  end.

Definition signal_defined (partial : bool) (state : State) (signal : SignalShape) : bool :=
  match signal with
  | ScalarSignal id width => bits_defined partial width (sfind id state)
  | ArraySignal id width low count =>
      (match sfind id state with
       | Sret (HMapArr elements) =>
           array_keys_unique elements &&
           forallb (fun entry => (low <=? fst entry) &&
                                (fst entry <? low + Z.of_nat count)) elements
       | _ => false
       end) &&
      forallb (fun offset =>
        bits_defined partial width
          (match hfind [HEltVid id; HEltInd (Build_SZ (low + Z.of_nat offset) 32 false)] state with
           | Some value => Sret value
           | None => Fail TrsNotSupported
           end)) (seq 0 count)
  end.

Definition signals_defined (partial : bool) (signals : list SignalShape) (state : State) : bool :=
  module_state_shape state && forallb (signal_defined partial state) signals.

Definition input_signals_0 : list SignalShape := [
  ScalarSignal 0%nat 2 (* func3 *);
  ScalarSignal 1%nat 1 (* is_word *);
  ScalarSignal 2%nat 32 (* src1_rdata *);
  ScalarSignal 3%nat 32 (* src2_rdata *)
].

Definition input_signals : list SignalShape := List.concat [
  input_signals_0
].

Definition register_signals : list SignalShape := List.concat [

].

Definition settled_signals_0 : list SignalShape := [
  ScalarSignal 0%nat 2 (* func3 *);
  ScalarSignal 1%nat 1 (* is_word *);
  ScalarSignal 2%nat 32 (* src1_rdata *);
  ScalarSignal 3%nat 32 (* src2_rdata *);
  ScalarSignal 4%nat 32 (* result *);
  ScalarSignal 5%nat 1 (* a_signed *);
  ScalarSignal 6%nat 1 (* b_signed *);
  ScalarSignal 7%nat 33 (* a_ext *);
  ScalarSignal 8%nat 33 (* b_ext *);
  ScalarSignal 9%nat 64 (* prod *)
].

Definition settled_signals : list SignalShape := List.concat [
  settled_signals_0
].

Definition inputs_defined (state : State) := signals_defined false input_signals state.

Definition partial_inputs_defined (state : State) := signals_defined true input_signals state.

Definition registers_defined (state : State) := signals_defined false register_signals state.

Definition settled_defined (state : State) := signals_defined false settled_signals state.

Inductive Inputs : Set := WrapInputs (state : State).
#[local] Instance structured_Inputs : StructuredState Inputs := {| from_state := fun s => if partial_inputs_defined s then Sret (WrapInputs (hfilter generated_inputs s)) else Fail TrsNotSupported; to_state := fun s => match s with WrapInputs v => v end |}.

Inductive Flops : Set := WrapFlops (state : State).
#[local] Instance structured_Flops : StructuredState Flops := {| from_state := fun s => if registers_defined s then Sret (WrapFlops HMapEmpty) else Fail TrsNotSupported; to_state := fun s => match s with WrapFlops v => v end |}.

Inductive Children := NoChildren.

Definition child_transitions (children : Children) : MTrss := fmapEmpty.

Record Implementation := { implementation_children : Children; implementation_certificate : MTrsOf generated_module fmapEmpty (child_transitions implementation_children) Inputs Flops }.

Definition implementation_transition (implementation : Implementation) := mtrsof_mtrs (implementation_certificate implementation).

Definition generated_evaluator (children : Children) := trsVModuleDecl_IFF generated_decls fmapEmpty HMapEmpty (child_transitions children) generated_module.

Definition generated_cycle (children : Children) (inputs registers : State) (snapshot : IFF) := LFP (hupds (hfilter generated_inputs inputs) HMapEmpty, HMapEmpty) (generated_evaluator children) snapshot.

Record Sample := { sample_state : IFF }.

Local Notation "'sv_connections' pcs" := pcs (in custom ce_top at level 100, pcs custom ce_portconn at level 97).

Definition generated_monitors_defined (sample : Sample) := True.

Definition generated_sample (children : Children) (inputs registers : State) (sample : Sample) := generated_cycle children inputs registers (sample_state sample) /\ settled_defined (fst (sample_state sample)) = true /\ generated_monitors_defined sample.

Definition generated_assumes (sample : Sample) := True.

Definition generated_asserts (sample : Sample) := True.

Definition generated_initial (state : State) := registers_defined state = true.

Fixpoint registers_at (init_state : State) (trace : nat -> Sample) (k : nat) : State := match k with O => hfilter generated_registers init_state | S j => hfilter generated_registers (hupds (registers_at init_state trace j) (snd (sample_state (trace j)))) end.

Definition generated_legal_trace (children : Children) (init_state : State) (inputs : nat -> State) (trace : nat -> Sample) (k : nat) := generated_initial init_state /\ (True) /\ forall j, (j <= k)%nat -> inputs_defined (inputs j) = true /\ generated_sample children (inputs j) (registers_at init_state trace j) (trace j) /\ generated_assumes (trace j).
