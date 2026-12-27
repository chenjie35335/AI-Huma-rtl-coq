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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
Module NpcNextStage.
Import ReadZero NpcNextPacket NpcNextPort.
Record stage := Stage {
  line : WbRobLine.path; choice:link; fill:link; gated:link; out:link }.
Definition pulse s := WbRobLine.pulse (line s).
Definition mux k g x y := drives k 32 (VExprCond (op g) (op x) (op y)).
Definition wired l n s prev :=
  WbRobLine.wired_line (port l) n (line s) /\
  mux (choice s) (branch l) (data l) prev /\
  mux (gated s) (pulse s) (choice s) (fill s) /\
  input_at (id (fill s)) (ReadZero.page (fill s)) (idx (fill s)) /\
  mux (out s) (pulse s) (gated s) prev.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation G := (Select.good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Lemma default_input k g x y v :
  mux k g x y -> input_at (id y) (ReadZero.page y) (idx y) ->
  B (id g) true -> G (op x) v -> G (op k) v.
Proof.
  intros T I A [N X]. destruct (U _ _ _ I) as [u Y].
  split;[exact N|]. apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same;[lia|exact N|].
  unfold ev,op. cbn [evalExpr]. fold (ev d st). unfold op in X. rewrite X.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in A. unfold rd in Y. rewrite A,Y. reflexivity.
Qed.
Lemma write l n s prev :
  wired l n s prev -> atwidth prev 32 -> 0<=n<128 ->
  hit st l n = true -> control st l ->
  G (op (out s)) (NpcNextBru.diag st l).
Proof.
  intros [T [C [E [F M]]]] P N A K.
  pose proof (select d st H _ _ _ T N) as W. rewrite A in W.
  apply andb_true_iff in A as [I _]. destruct (payload _ _ H _ I K) as [R D].
  pose proof (get d st H _ _ _ _ P) as Y.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ C ltac:(lia) R D Y) as X.
  exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ _ M ltac:(lia) W
    (default_input _ _ _ _ _ E F W X) Y).
Qed.
Lemma bypass l n s prev z :
  wired l n s prev -> 0<=n<128 -> hit st l n = false ->
  G (op prev) z -> G (op (out s)) z.
Proof.
  intros [T [C [E [F M]]]] N A X.
  pose proof (select d st H _ _ _ T N) as W. rewrite A in W.
  exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ M ltac:(lia) W
    (get d st H _ _ _ _ (width_of _ _ _ E)) X).
Qed.
End Run.
Record path := Path { low : link; first : stage; last : stage }.
Definition valid n r := atwidth (low r) 32 /\
  wired false n (first r) (low r) /\ wired true n (last r) (out (first r)).
Definition selected st n (l:bool) :=
  hit st l n = true /\ control st l /\ (l = false -> hit st true n = false).
Lemma apply_path d st r l n :
  observed d st -> routed d st -> valid n r -> 0<=n<128 ->
  selected st n l ->
  Select.good d st 32 (op (out (last r))) (NpcNextBru.diag st l).
Proof.
  intros H U [P [A B]] N [T [K R]]. destruct l.
  - exact (write _ _ H U _ _ _ _ B (width_of _ _ _ (proj2 (proj2 (proj2 (proj2 A))))) N T K).
  - exact (bypass _ _ H _ _ _ _ _ B N (R eq_refl) (write _ _ H U _ _ _ _ A P N T K)).
Qed.
End NpcNextStage.
