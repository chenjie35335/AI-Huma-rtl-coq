From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge HumaDutWbRobRetained HumaDutPipeline HumaDutGprIqMask HumaDutGprOpIqPacket.
Module PipelineIssue.
Import GprIqMask Bus LoadLogic.
Section Row.
Variables (rows ports lanes:nat) (held:State->nat->Z) (active:State->nat->bool)
 (fresh port arg:nat->Z) (put take:nat->gates) (same:Z->Z->Prop).
Hypothesis refl:forall u,same u u.
Hypothesis trans:forall u v w,same u v -> same v w -> same u w.
Hypothesis step:forall init env s j i,
 DutTrace.legal init env s (S j) -> (i<rows)%nat ->
 let st:=fst(s j) in flag st PhysicalGuard.running=true ->
 same (held (fst(s(S j))) i) (if active st i then word st (fresh i) else held st i).
Hypothesis fire:forall d st i p,observed d st -> (i<rows)%nat -> owner st (put i) ports p -> active st i=true.
Hypothesis write:forall d st i p,observed d st -> (i<rows)%nat -> owner st (put i) ports p ->
 word st (fresh i)=GprOpIqPacket.payload (word st (port p)).
Hypothesis read:forall d st l i,observed d st -> (l<lanes)%nat -> owner st (take l) rows i ->
 word st (arg l)=held st i.
Definition bound (s:nat->IFF) t j i := (S(S t)<=j)%nat /\ (i<rows)%nat /\
 forall q, (S(S t)<=q<j)%nat -> active (fst(s q)) i=false.
Lemma keep init env s t j i :
  DutTrace.legal init env s j -> bound s t j i ->
  (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
  same (held (fst(s j)) i) (held (fst(s (S(S t)))) i).
Proof.
 intros L (B&I&P) R.
 refine (Pipeline.stable same refl trans
   (DutTrace.legal init env s) (fun q=>held (fst(s q)) i)
   (fun q=>flag (fst(s q)) PhysicalGuard.running=true /\ active (fst(s q)) i=false)
   (DutEdge.previous init env s) _ (S(S t)) j L B _).
 - intros q H [Run NoWrite]. pose proof (step _ _ _ _ _ H I Run) as C.
   now rewrite NoWrite in C.
 - intros q Q. split;[apply R;lia|exact (P q Q)].
Qed.
Theorem transfer init env s t j i p l :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 bound s t j i -> (l<lanes)%nat ->
 owner (fst(s(S t))) (put i) ports p -> owner (fst(s j)) (take l) rows i ->
 same (word (fst(s j)) (arg l)) (GprOpIqPacket.payload (word (fst(s(S t))) (port p))).
Proof.
 intros L Run B L6 Put Take.
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L T) as K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
 pose proof (fire d _ i p H I Put) as A.
 pose proof (step _ _ _ _ _ K I (Run (S t) ltac:(lia))) as C.
 rewrite A in C. rewrite (write _ _ _ _ H I Put) in C.
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 rewrite (read _ _ _ _ J L6 Take). exact (trans _ _ _ (keep _ _ _ _ _ _ L B Run) C).
Qed.
End Row.
End PipelineIssue.
