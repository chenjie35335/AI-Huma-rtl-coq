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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutBus HumaDutMatchExtract HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBOrigin HumaDutWbRobOrdinary HumaDutWbRobRetained
 HumaDutGprOriginMatch HumaDutGprIqGrant HumaDutCsrPathIqSrcRead HumaDutCsrPathRowIssue
 HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutRobDoneEnqueue HumaDutGuard.
Import Bus MatchExtract StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutCsrPathIqOperandMap HumaDutRobDoneDispatch.
From Huma Require Import HumaDutCsrPathIqOperandIssue HumaDutCsrPathIqOperandMask HumaDutPrfBank.
Module CsrPathIqOperandRoute.
Import CsrPathIqOperandIssue CsrPathIqOperandMap NpcDeepLdIqPrf.
Definition use (z:Z) (b:bool):=
 let e:=CsrPathIqOperandMask.decoded z in if b then snd e else fst e.
Definition address st m z b:=
 StqFastTypeQBDVersion.read_at st m (CsrPathIqOperandMap.src (GprOriginMatch.insn z) b).
Definition value st b u en a:=
 if (en=?0)||(a=?0) then 0 else
 if flag st (ReadZero.id (byp (lane b u))) then word st (ReadZero.id (src (lane b u))) else PrfBank.read st a.
Definition fields (s:nat->IFF) t m j u p :=
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 forall b, part (fst(s j)) (lane b u) (vbit b) 1=use z b /\
 (cut z 8 1=0 -> (b=false -> x mod 128<>55) ->
  let a:=address (fst(s p)) m z b in
  tag (fst(s j)) b u=a /\ source (fst(s j)) b u=value (fst(s j)) b u (use z b) a).
Theorem issued init env s j u :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 flag (fst(s j)) (CsrPathRowLaunch.emit u)=true ->
 exists t m r p,CsrPathRowIssue.route s t m j u /\
 GprIqGrant.route s t m j (GprIqLayout.arg u) /\
 RobEnqueue.active (fst(s(S t))) m /\
 CsrPathRowIssue.tag (fst(s j)) u=RobDispatch.index (fst(s(S t))) m /\
 sampling env s (S t) m r p /\ fields s t m j u p.
Proof.
 intros L J U E.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ L J U E) as (t&m&O&G&A&X&R).
 assert (T:(S t<j)%nat) by (destruct G as (x&b&l&[Y _]&_);lia).
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia) A) as (r&D&_).
 pose proof (proj1 A) as I.
 assert (Run:forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true)
   by exact (fun q Q=>proj2 (proj2 (R q Q))).
 destruct (CsrPathIqOperandMap.issued _ _ _ _ _ _ _ _ L A D Run G) as (p&W&H).
 exists t,m,r,p. refine (conj O (conj G (conj A (conj X (conj W _))))).
 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) I) as Z.
 unfold fields. cbv zeta. intro b.
 assert (V:part (fst(s j)) (lane b u) (vbit b) 1=use (WbRobOrdinary.packet s t m) b).
 { unfold use,part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id b _ U),<-Z. destruct b;[exact F2|exact F1]. }
 split;[exact V|]. intros B C. cbv zeta.
 assert (Y:tag (fst(s j)) b u=address (fst(s p)) m (WbRobOrdinary.packet s t m) b).
 { unfold tag,part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id b _ U).
   destruct b;[exact (H B true C)|exact (H B false C)]. }
 split;[exact Y|]. unfold source,skip. rewrite V,Y. reflexivity.
Qed.
End CsrPathIqOperandRoute.
