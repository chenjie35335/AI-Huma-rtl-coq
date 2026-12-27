(* Bind the load report to the actual generated CheckerWithAction monitor.
   The remaining interface assumptions concern the two circuit views at
   a slot, DTLB physical address correspondence and ROB/LDQ ownership. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaLoad HumaRead HumaStoreChecker.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls wfind.

Definition gen189 : @VExpr nat :=
  VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid) (VExprId w_specCore_io_mem_read_valid).

Lemma gen189_connection s :
  settled s 57 -> read s w__GEN_189 = eval s gen189.
Proof. exact (fun H => H). Qed.

Section Guard.
Context (s : Sample) (commit check load : bool).
Hypotheses (C : read s w_io_instCommit_valid = flag commit)
  (K : read s w__checkInst_T_4 = flag check)
  (V : read s w_specCore_io_mem_read_valid = flag load)
  (Gen : settled s 57).

Lemma gen189_value : read s w__GEN_189 = flag (commit && load).
Proof.
  rewrite (gen189_connection _ Gen).
  unfold read in C,V. unfold eval, gen189. cbn [evalExpr].
  rewrite C,V. exact (band_flag commit load).
Qed.

Lemma load_guards :
  (commit && check = true -> read s w_io_mem_read_valid = flag load) ->
  (commit && check && load = true ->
     exists a w,
       read s w_io_mem_read_addr = bits 32 a /\
       read s w_specCore_io_mem_read_addr = bits 32 a /\
       read s w_io_mem_read_memWidth = bits 6 w /\
       read s w_specCore_io_mem_read_memWidth = bits 6 w) ->
  HumaGuarded s 17 /\ HumaGuarded s 19 /\ HumaGuarded s 20.
Proof.
  intros Enable Payload. pose proof gen189_value as G.
  unfold read in C,K,V,G.
  split; [|split]; intros g x Hg He On.
  - change (eval s (VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid)
                  (VExprId w__checkInst_T_4)) = Sret g) in Hg.
    unfold eval in Hg. cbn [evalExpr] in Hg. rewrite C,K in Hg.
    change (band (flag commit) (flag check) = Sret g) in Hg.
    rewrite band_flag in Hg. specialize (Enable (enabled _ _ Hg On)).
    exact (equal_wires s _ _ (Z.b2z load) 1 x Enable V He).
  - change (eval s (VExprBinOp VBinBAnd gen189 (VExprId w__checkInst_T_4)) = Sret g) in Hg.
    unfold eval, gen189 in Hg. cbn [evalExpr] in Hg. rewrite C,V,K in Hg.
    change (band (band (flag commit) (flag load)) (flag check) = Sret g) in Hg.
    rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
    rewrite !andb_true_iff in H. destruct Payload as [a [w [A [B _]]]].
    + rewrite !andb_true_iff. tauto.
    + exact (equal_wires s _ _ a 32 x A B He).
  - change (eval s (VExprBinOp VBinBAnd (VExprId w__GEN_189)
                   (VExprId w__checkInst_T_4)) = Sret g) in Hg.
    unfold eval in Hg. cbn [evalExpr] in Hg. rewrite G,K in Hg.
    change (band (flag (commit && load)) (flag check) = Sret g) in Hg.
    rewrite band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
    rewrite !andb_true_iff in H. destruct Payload as [a [w [_ [_ [A B]]]]].
    + rewrite !andb_true_iff. tauto.
    + exact (equal_wires s _ _ w 6 x A B He).
Qed.
End Guard.

(* Signed and unsigned encodings share the low two function bits. *)
Definition load_bits (f : N) : N :=
  match (f mod 4)%N with 0%N => 8%N | 1%N => 16%N | _ => 32%N end.
Definition legal_load (f : N) :=
  In f [0%N;1%N;2%N;4%N;5%N].
Lemma load_size f : legal_load f -> Z.of_N (load_bits f) = 8 * 2^(Z.of_N f mod 4).
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
Qed.

Definition load_enable (valid : bool) (itype : Z) (trap : bool) :=
  valid && (itype =? 5) && negb trap.

Definition report_or_zero (r : option LoadMonitor.report) :=
  match r with
  | Some x => x
  | None => LoadMonitor.Build_report false false 0 0 0 0
  end.

Inductive load_contract (s : Sample) : Prop :=
| ReportLoad newer c older f check :
    settled s 57 ->
    read s w_io_instCommit_valid = flag true ->
    read s w__checkInst_T_4 = flag check ->
    Forall (fun n => LoadMonitor.port n = None) newer ->
    LoadMonitor.clear c = false -> LoadMonitor.wb_valid c = true ->
    LoadMonitor.ld_v c = true -> LoadMonitor.deferred c = false ->
    LoadMonitor.seen (LoadMonitor.sample c) = true ->
    legal_load f -> LoadMonitor.width (LoadMonitor.sample c) = load_bits f ->
    read s w_io_mem_read_valid = flag (load_enable true 5 false) ->
    read s w_io_mem_read_addr = bits 32 (Z.of_N (LoadMonitor.physical
      (report_or_zero (LoadMonitor.history (newer ++ c :: older))))) ->
    read s w_io_mem_read_memWidth = bits 6 (Z.of_N (LoadMonitor.width
      (report_or_zero (LoadMonitor.history (newer ++ c :: older))))) ->
    read s w_specCore_io_mem_read_valid = flag true ->
    read s w_specCore_io_mem_read_addr =
      bits 32 (Z.of_N (LoadMonitor.physical (LoadMonitor.sample c))) ->
    read s w_specCore_io_mem_read_memWidth = bits 6 (8 * 2^(Z.of_N f mod 4)) ->
    load_contract s
| NoLoad commit check itype trap :
    settled s 57 ->
    read s w_io_instCommit_valid = flag commit ->
    read s w__checkInst_T_4 = flag check ->
    (itype <> 5 \/ trap = true) ->
    read s w_io_mem_read_valid = flag (load_enable commit itype trap) ->
    read s w_specCore_io_mem_read_valid = flag false ->
    load_contract s
| IdleLoad commit check load :
    settled s 57 ->
    read s w_io_instCommit_valid = flag commit ->
    read s w__checkInst_T_4 = flag check ->
    read s w_specCore_io_mem_read_valid = flag load ->
    commit && check = false ->
    load_contract s.

Theorem load_guarded s : load_contract s ->
  HumaGuarded s 17 /\ HumaGuarded s 19 /\ HumaGuarded s 20.
Proof.
  intros [newer c older f k G C K Quiet Clear W L D Seen Legal Width DV DA DW V A B
         |v k t e G C K No DV V
         |v k l G C K V Idle].
  - apply (load_guards s true k true C K V G).
    + exact (fun _ => DV).
    + intros _. destruct (LoadMonitor.load_at_retirement newer c older Quiet Clear W L D Seen) as [R _].
      rewrite R in DA,DW. cbn [report_or_zero] in DA,DW.
      rewrite Width, (load_size _ Legal) in DW.
      exists (Z.of_N (LoadMonitor.physical (LoadMonitor.sample c))), (8 * 2^(Z.of_N f mod 4)).
      split; [exact DA|]. split; [exact A|]. split; [exact DW|exact B].
  - apply (load_guards s v k false C K V G).
    + intros _. unfold load_enable in DV. destruct No as [T | ->].
      * apply Z.eqb_neq in T. rewrite T, andb_false_r in DV. exact DV.
      * rewrite andb_false_r in DV. exact DV.
    + rewrite andb_false_r. discriminate.
  - apply (load_guards s v k l C K V G); rewrite Idle; discriminate.
Qed.

Print Assumptions load_guarded.
