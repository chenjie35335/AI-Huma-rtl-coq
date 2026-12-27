From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux HumaDutPack HumaDutStq HumaDutStqStaBare
 HumaDutStqStaRequest.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDChoice
 HumaDutPtwNextDSolve HumaDutExMulCapture.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice ExMulCapture.

From Huma Require Import HumaDutNpcDeepStaTlbChain.
Import NpcDeepStaTlbChain.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutPipelineLoadPaMode.
Module NpcDeepLoadTlbPass.
Record step:=Step {out_:link; tag:tap; req:bool; other:arm}.

Definition select x a:=let b:=expr_of (other x) in
 VExprCond (tap_expr 1 (tag x)) (if req x then a else b) (if req x then b else a).
Fixpoint last xs v st:=match xs with []=>v|x::ys=>last ys (word st (id (out_ x))) st end.
Fixpoint certificate f g (fs:facts) w xs a:=match xs with
 |[]=>true
 |x::ys=>tapb f (tag x) 1 && known fs (place (tag x) 0) (req x) &&
 PtwDChoice.ok f g w (other x) && lineb f (out_ x) w false (select x a) &&
 certificate f g fs w ys (op (out_ x)) end.
Lemma sound ps qs fs w xs a:
 certificate (cache cells ps) (cache inputs qs) fs w xs a=certificate cell ext fs w xs a.
Proof.
 revert a. induction xs as [|x xs IH];intro a;[reflexivity|].
 cbn [certificate]. rewrite IH,(PtwDSolve.tap_eq ps),(PtwDSolve.branch_eq ps qs).
 unfold lineb,cell;now rewrite !cache_ok.
Qed.
Lemma carry d st fs w xs a v:observed d st -> routed d st -> holds st fs -> 0<w ->
 Select.good d st w a v -> certificate cell ext fs w xs a=true -> last xs v st=v.
Proof.
 intros H U F W. revert a v. induction xs as [|x xs IH];intros a v [Q P];[reflexivity|].
 cbn [certificate last]. rewrite !andb_true_iff. intros [[[[T K] O] D] B].
 apply line_ok in D. pose proof (width_of _ _ _ D) as A.
 rewrite (IH (op (out_ x)) _ (PhysicalPc.get _ _ H _ _ _ _ A) B).
 pose proof (PtwDPaths.ctrl _ _ H _ (tap_ok _ _ T)) as L. rewrite (fact _ _ _ _ F K) in L.
 destruct (defined _ _ H U _ _ O) as [v0 J].
 apply (ExLoadMux.write _ _ H _ _ _ A).
 apply (Frame.compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact Q|].
 unfold select,ev. cbn [evalExpr]. fold (ev d st). rewrite L. destruct (req x);now rewrite J,P.
Qed.
Definition stage x:=Wire 32 (direct (out_ x) 32).
Fixpoint finish xs a:=match xs with []=>a|x::ys=>finish ys (stage x) end.
Definition check f g fs xs a:=certificate f g fs 32 xs (expr a).
Lemma restore ps qs fs xs a:
 check (cache cells ps) (cache inputs qs) fs xs a=check cell ext fs xs a.
Proof. exact (sound ps qs fs 32 xs (expr a)). Qed.
Lemma preserved d st fs xs a:observed d st -> routed d st -> holds st fs -> ArbBus.valid a -> width a=32 ->
 check cell ext fs xs a=true -> val st (finish xs a)=val st a.
Proof.
 intros H U F V W D. pose proof (evaluate _ _ _ H V) as P. rewrite W in P.
 assert (L:forall ys b,val st (finish ys b)=last ys (val st b) st).
 { induction ys;intro b;[reflexivity|]. cbn [finish last]. rewrite IHys. reflexivity. }
 rewrite L. exact (carry _ _ _ 32 _ _ _ H U F ltac:(lia) P D).
Qed.
Definition vars i:=let w:=wires i in [((id (hit w),0),false);((id (off w),0),false);
 ((id (noncanon w),0),false);((id (PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i))),0),true)]++
 map (fun x=>(place (fst x) 0,snd x)) (NpcDeepLoadTlbWalk.guards i).
Lemma facts_ok d st i:observed d st -> (i<4)%nat -> NpcDeepLoadTlbLane.valid st (path_at i) ->
 NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 routed d st -> agree st (NpcDeepLoadTlbWalk.guards i) -> holds st (vars i).
Proof.
 intros H I V M K U J. destruct (NpcDeepLoadTlbReply.accepted _ _ _ H U I V M) as [X [Y _]].
 destruct (NpcDeepLoadTlbLane.checked _ I) as (_&_&_&B&C&_).
 destruct (controls _ I) as (T&_).
 destruct (PipelineLoadPaMode.pins (path_at i) ltac:(unfold path_at;lia)) as (X1&Y1&Z1&U1&A1&B1&C1&E1&P&G1&_).
 unfold NpcDeepLoadTlbLane.valid in V. rewrite (PipelineLoadPaMode.conjunction _ _ H _ _ _ X1 A1 B1),
 (PipelineLoadPaMode.conjunction _ _ H _ _ _ Y1 C1 E1),(PipelineLoadPaMode.conjunction _ _ H _ _ _ Z1 P G1) in V.
 pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))) as A.
 intros p b [R|[R|[R|[R|R]]]];try (inversion R;subst).
 - exact (eq_trans (sense_of _ _ _ H T) K).
 - exact (eq_trans (sense_of _ _ _ H B) X).
 - exact (eq_trans (sense_of _ _ _ H C) Y).
 - exact (eq_trans (sense_of _ _ _ H P) A).
 - revert R J. generalize (NpcDeepLoadTlbWalk.guards i). intro xs. induction xs as [|[x c] xs IH].
   + intros [].
   + intros [E|E] [D G];[cbn in E;inversion E;subst;auto|exact (IH E G)].
Qed.
End NpcDeepLoadTlbPass.

