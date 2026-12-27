From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutBus HumaDutReadZero HumaDutExLoadMux HumaDutStqDataPath
 HumaDutStqDataLive HumaDutStqDataMerge HumaDutStqDataForward HumaDutStqFastBits
 HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqOperands HumaDutNpcDeepLdIqPrf.
Module PipelineBypass.
Import StqDataPath StqDataMerge StqDataForward NpcDeepLdIqPrf.
Definition channels := delayed ++ live_producers.
Definition result st c := StqDataMerge.read st 32 (StqDataPath.x c).
Definition covers st a y :=
 forall c, In c channels -> hit st a c=true -> Z.lor (result st c) y=y.
Lemma fold st a cs y :
 Z.lor (merged st a cs) y=y <->
 forall c,In c cs -> hit st a c=true -> Z.lor (result st c) y=y.
Proof.
 induction cs as [|c cs IH].
 - cbn [merged map fold_right In]. rewrite Z.lor_0_l. intuition.
 - change (merged st a (c::cs)) with (Z.lor (term st a c) (merged st a cs)).
   rewrite StqFastBits.absorb,IH. unfold term at 1. cbn [In].
   destruct (hit st a c) eqn:H.
   + split;[intros [B R] k [<-|I] K;[exact B|exact (R k I K)]|].
     intro F. split;[apply (F c);auto|intros;apply F;auto].
   + rewrite Z.lor_0_l. split;[intros [_ R] k [<-|I] K;[congruence|exact (R k I K)]|].
     intro F. split;[reflexivity|intros;apply F;auto].
Qed.
Lemma merge st a xs ys : merged st a (xs++ys)=Z.lor (merged st a xs) (merged st a ys).
Proof.
 unfold merged. rewrite map_app. induction (map (term st a) xs);cbn [app fold_right].
 - now rewrite Z.lor_0_l.
 - now rewrite IHl,Z.lor_assoc.
Qed.
Lemma exact_read st a c : In c channels -> hit st a c=true ->
 (NpcDeepLdIqNetworks.read st a=result st c <-> covers st a (result st c)).
Proof.
 intros I H.
 assert (SomeHit:existsb (hit st a) channels=true) by (apply existsb_exists;exists c;auto).
 unfold NpcDeepLdIqNetworks.read,bypass.
 rewrite <-late_hit,<-late_value,<-merge. unfold fast.
 unfold channels in SomeHit. rewrite existsb_app in SomeHit. rewrite SomeHit.
 change (merged st a channels=result st c <-> covers st a (result st c)).
 split.
 - intro E. unfold covers. apply (proj1 (fold _ _ _ _)). rewrite E. apply Z.lor_diag.
 - intro C. pose proof (proj2 (fold _ _ _ _) C) as F.
   pose proof (proj1 (fold st a channels (merged st a channels)) (Z.lor_diag _) c I H) as P.
   rewrite Z.lor_comm in P. exact (eq_trans (eq_sym P) F).
Qed.
Theorem physical init env s j b u c : DutTrace.legal init env s j -> (u<8)%nat ->
 let st:=fst(s j) in let a:=tag st b u in skip st b u=false ->
 In c channels -> hit st a c=true ->
 (Bus.word st (ReadZero.id (outp (lane b u)))=result st c <-> covers st a (result st c)).
Proof.
 intros L U st a En I H. destruct (ExLoadMux.frame _ _ _ _ L) as [d [R T]].
 rewrite (NpcDeepLdIqOperands.port d st R T b u U),(NpcDeepLdIqNetworks.port_data d st b u R U),En.
 exact (exact_read st a c I H).
Qed.
End PipelineBypass.
