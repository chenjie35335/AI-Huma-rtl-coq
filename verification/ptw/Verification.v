From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.

From HumaPtw Require Export Circuit.


Definition generated_decls : Decls := declsVModuleDecl generated_module.

(* A well-formed flat bit-vector state, expressed using native HMap/SZ values.
   This is an input/initial-state specification, not a replacement state model. *)
Definition generated_defined (fields : list (SignalIds.vid * Z)) (state : State) : Prop :=
  forall id width, In (id, width) fields ->
    exists bits, sfind id state = Sret (HMapBits bits) /\
      szof bits = width /\ snof bits = false /\ 0 <= zof bits < 2 ^ width.


Import ListNotations.

Definition generated_input_fields : list (SignalIds.vid * Z) :=
  [(SignalIds.pte, 32);
   (SignalIds.level, 1)].

Definition generated_register_fields : list (SignalIds.vid * Z) :=
  [].

Definition generated_signal_fields : list (SignalIds.vid * Z) :=
  [(SignalIds.pte, 32);
   (SignalIds.level, 1);
   (SignalIds.fault, 1);
   (SignalIds.pointer, 1);
   (SignalIds.leaf, 1);
   (SignalIds.ppn, 20);
   (SignalIds.perm, 8);
   (SignalIds.pte_w, 64);
   (SignalIds.v, 1);
   (SignalIds.r, 1);
   (SignalIds.w, 1);
   (SignalIds.x, 1);
   (SignalIds.rsvd_hi, 1);
   (SignalIds.reserved, 1);
   (SignalIds.is_leaf_enc, 1);
   (SignalIds.misaligned, 1)].

(* Reading an observer result never turns an undefined assertion into true. *)
Definition generated_observed (id : SignalIds.vid) (result : trsOk (State * State * Value)) : option Z :=
  match result with
  | Sret ((updates, _), _) =>
      match sfind id updates with
      | Sret (HMapBits bits) => if (szof bits =? 1) then Some (zof bits) else None
      | _ => None
      end
  | _ => None
  end.

Definition generated_monitors_defined (state : State) : Prop :=
  True.

Definition generated_assumes (state : State) : Prop :=
  True.

Definition generated_asserts (state : State) : Prop :=
  True.

Definition generated_input_at (values : State) (k : nat) : State := values.


(* Native least-fixed-point semantics. No custom settling loop or silent
   failure-to-empty-state transition is used in the verification relation. *)
Definition generated_evaluator :=
  trsVModuleDecl_IFF generated_decls fmapEmpty HMapEmpty fmapEmpty generated_module.
Definition generated_cycle (inputs registers : State) (snapshot : IFF) : Prop :=
  LFP (hupds (hfilter generated_inputs inputs) registers, HMapEmpty)
      generated_evaluator snapshot /\
  generated_defined generated_signal_fields (fst snapshot).
Definition generated_trace := nat -> IFF.
Fixpoint generated_registers_at (init_state : State) (trace : generated_trace) (k : nat) : State :=
  match k with
  | O => hfilter generated_registers init_state
  | S j => hfilter generated_registers
      (hupds (generated_registers_at init_state trace j) (snd (trace j)))
  end.
Definition generated_legal_sample (init_state : State) (inputs : nat -> State)
    (trace : generated_trace) (j : nat) : Prop :=
  generated_defined generated_input_fields (generated_input_at (inputs j) j) /\
  generated_cycle (generated_input_at (inputs j) j) (generated_registers_at init_state trace j) (trace j) /\
  generated_monitors_defined (fst (trace j)) /\
  generated_assumes (fst (trace j)).
Definition generated_legal_trace init_state inputs trace (k : nat) : Prop :=
  forall j, (j <= k)%nat -> generated_legal_sample init_state inputs trace j.

(* Finite execution is upstream's iterator; a finite run is not a proof that
   a fixed point has been reached. Goals use generated_cycle above. *)
Definition generated_run (inputs registers : State) (iterations : nat) :=
  trsM_iff_rep generated_decls fmapEmpty HMapEmpty fmapEmpty generated_module
    (hupds (hfilter generated_inputs inputs) (hfilter generated_registers registers), HMapEmpty)
    iterations.
