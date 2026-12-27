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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
From Huma Require Import HumaDutExDivLoad.
From Huma Require Import HumaDutExDivTag.
From Huma Require Import HumaDutExDivPayload.
From Huma Require Import HumaDutExDivTrans HumaDutExDivWin HumaDutExDivBus HumaDutExDivRoute
 HumaDutArbResults.
Module ExDivTrace.
Import ExDiv ExDivSign ExDivTrans ExDivRoute ExDivBus ExDivWin.
Record interface := Ifc { unit_inst:unit_desc; arbiter:arb; bus_port:port; slot:nat; out_key:Z }.
Definition ifc0 := Ifc unit0 arb0 port0 8 53440.
Definition ifc1 := Ifc unit1 arb1 port1 6 53447.
Definition checked b :=
 let z:=unit_inst b in
 certified z /\ ExDivSign.valid (path_q z) /\ priority (ctl z) (arbiter b) /\
 wired (ctl z) (path_q z) (bus_port b) /\ connected (arbiter b) (bus_port b) (slot b) (out_key b).
Lemma port0_ok : checked ifc0.
Proof. exact (conj ExDivTrans.checked0 (conj ExDivSign.checked0 (conj ExDivWin.checked0
 (conj ExDivBus.checked0 ExDivRoute.checked0)))). Qed.
Lemma port1_ok : checked ifc1.
Proof. exact (conj ExDivTrans.checked1 (conj ExDivSign.checked1 (conj ExDivWin.checked1
 (conj ExDivBus.checked1 ExDivRoute.checked1)))). Qed.
Section Circuit.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF).
Definition st j := fst (snapshots j).
Definition rst j := flag (env j) reset_n_id.
Lemma timing j : DutTrace.legal start env snapshots (S j) ->
 exists d, observed d (st j) /\ DutEdge.updates d (st j) (st (S j)) /\
 routed d (st j) /\ rd d (st j) 2 = value 1 (Z.b2z (rst j)).
Proof.
 intro Legal. destruct (DutEdge.previous _ _ _ _ Legal) as (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
 exists (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m). split.
 2: { split;[exact (DutEdge.on_trace _ _ _ _ Legal m M)|].
    pose proof (DutInput.on_trace _ _ _ _ Legal m M j ltac:(lia)) as X.
    assert (Def:forall p n e,row_at inputs p n=Some e -> DutTrace.defined (env j) e).
    { intros. exact (proj1 (Forall_forall _ _) (proj1 (Sample j (Nat.le_refl _))) _
        (NS.row_in _ _ _ _ _ I H)). }
    split.
    - intros k p n T. unfold input_at in T.
      destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E;[|contradiction].
      destruct addr;[contradiction|]. change (h=k) in T. subst k.
      destruct (Def _ _ _ E) as [v [_ Y]]. eexists. exact (eq_trans (X _ _ _ E) Y).
    - destruct (Def _ _ _ Retire.reset_row) as [v [W V]].
      change (0<=v<2) in W. change (sfind reset_n_id (env j)=value 1 v) in V.
      unfold rst,flag,word. rewrite V. refine (eq_trans (X _ _ _ Retire.reset_row) _).
      change (sfind reset_n_id (env j)=value 1 (Z.b2z (v=?1))). rewrite V.
      assert (v=0 \/ v=1) as [->| ->] by lia;reflexivity. }
  pose proof (Sample j (Nat.le_refl j)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  pose proof (layout_priority _ _ _ _ M I O R) as K.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  constructor; try assumption.
  - intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
    split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
  - intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
Qed.
Variable z:unit_desc.
Hypothesis Cert:certified z.
Definition state j := view (st j) z.
Definition drive j := input_at_unit (st j) z (rst j).
Definition log := DC.accepted state drive.
Definition only_rv32 j := forall n, (n<j)%nat -> rst n=true -> rv32 (st n) z.
Lemma history j : DutTrace.legal start env snapshots j -> only_rv32 j -> (0<j)%nat ->
 DC.invariant (log j) (state j) /\ full (st j) z.
Proof.
 induction j as [|j IH];[lia|].
 intros L W _.
 destruct (timing j L) as (d & H & U & R & Reset).
 destruct (trans _ _ _ H U R _ _ Cert Reset (W j ltac:(lia))) as [Valid [T F]].
 change (DC.trans (state j) (drive j) (state (S j))) in T.
 destruct j as [|k].
 - assert (A:rst O = false).
   { destruct L as (m & ins & outs & rows & M & I & O' & R' & _ & [_ Reset0] & _).
     unfold rst,flag,word. rewrite Reset0;reflexivity. }
   unfold DC.trans in T. change (DC.rst_n (drive O)) with (rst O) in T. rewrite A in T.
   split;intros B;change (DC.busy (state 1%nat)=true) in B;congruence.
 - destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(unfold only_rv32;intros;apply W;assumption || lia) ltac:(lia)) as [Inv G].
   split;[exact (DC.preserve _ _ _ _ Inv Valid T)|exact (F G)].
Qed.
Lemma complete j : DutTrace.legal start env snapshots (S j) -> only_rv32 j -> (0<j)%nat ->
 sel (st j) (done (ctl z))=true ->
 sel (st j) (is_half (path_q z))=false /\ exists u older, log j = u::older /\
 DC.dest (DC.saved (state j))=DC.destination u /\ DC.answer (state j) = DC.expected u.
Proof.
 intros L W P D.
 destruct (history j (DutEdge.previous _ _ _ _ L) W P) as [Inv Full].

 destruct (timing j L) as (d & H & U & R & Reset).
 pose proof (proj1 (control _ _ H _ _ _ (DC.issue (drive j))
    (DC.saved (state j)) (DC.data (state j)) (proj1 Cert) U Reset)) as E.
 change (sel (st j) (done (ctl z))=DC.complete (state j) (drive j)) in E.
 rewrite E in D. unfold DC.complete,DC.live in D. rewrite !andb_true_iff,Nat.eqb_eq in D.
 destruct D as [[B _] C]. split;[exact (Full B)|]. destruct (Inv B) as (u & n & A & [X Y] & Save & N & G).
 exists u,(tl (log j)). split;[exact A|]. split;[now rewrite Save|].
 apply DC.payload_result;[exact Save|]. replace n with 16%nat in G by lia.
 destruct (NativeDivision.active_edges_refine (DC.signed u) _ _ X Y) as (v & _ & Unique & Spec).
 rewrite (Unique _ G);exact Spec.
Qed.
End Circuit.
Definition selected_tag frame w :=
 (read_field frame w 101 7,read_field frame w 146 7,read_field frame w 145 1 =? 1).
Theorem writeback b start env snapshots j :
 checked b -> DutTrace.legal start env snapshots (S j) -> (0<j)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in let w:=bus_port b in
 only_rv32 env snapshots z j -> sel frame (done (ctl z))=true ->
 exists u older, log env snapshots z j = u::older /\
   word frame (id (winner (ctl z))) = 1 /\
   selected_tag frame w=DC.destination u /\ word frame (out_key b)=DC.expected u /\
   (permit frame w=true -> snd (DC.destination u)=true ->
     In (DC.expected u) (ArbResults.results frame (snd (fst (DC.destination u))))).
Proof.
 intros (C & V & P & W & N) L J z frame w Mode Done.
 destruct (complete _ _ _ _ C j L Mode J Done) as (Full & u & older & A & T & M).
 destruct (timing _ _ _ _ L) as (d & H & _).
 destruct (winner_value _ _ H _ _ _ _ W P V Done Full) as (_ & Win & _ & Tags & _).
 destruct (route _ _ H _ _ _ _ _ _ W P V N Done Full) as [Data Res].
 exists u,older. split;[exact A|]. split;[exact Win|]. split;[exact (eq_trans Tags T)|].
 split;[exact (eq_trans Data M)|]. rewrite <- T, <- M. exact Res.
Qed.
End ExDivTrace.
