From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutReadZero HumaDutArbMerge HumaDutArbEnable.
Import ReadZero.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataLive.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutCsrPathBypass HumaDutCsrIrq.
Import CsrPathBypass.
From Huma Require Import HumaDutWbRobMask HumaDutCsrPathBypassCache HumaDutResult HumaDutResultCheck HumaDutNpcDeepLdIqPrf.
From Huma Require Import HumaDutPrfBank HumaDutNpcDeepLdIqForwardPins.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepStaTlbPrfPort HumaDutNpcDeepStaTlbBypass
 HumaDutNpcDeepStaTlbRead HumaDutExLoadMux HumaDutStqStaReg HumaDutStqStaStage HumaDutStqFastTypeAmoCause
 HumaDutTrace HumaDutStqWrite HumaDutPc.
Module NpcDeepStaTlbPrfMux.
Import NpcDeepLdIqPrf NpcDeepStaTlbPrfPort NpcDeepStaTlbRead.
Definition packet st p:=word st (Stq.id (StqStaStage.uop p)).
Definition index st p:=StqWrite.cut (packet st p) 151 7.
Definition enable st p:=StqWrite.cut (packet st p) 125 1.
Definition value_of st p :=
 if (enable st p=?0)||(index st p=?0) then 0 else NpcDeepLdIqNetworks.read st (index st p).
Theorem source init env s j p :
 DutTrace.legal init env s j -> StqStaStage.member_port p ->
 let st:=fst(s j) in StqStaReg.sent st p StqStaReg.base=value_of st p.
Proof.
 intros L M st.
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 pose proof (proj1 (StqFastTypeAmoCause.index _ M)) as A.
 set (u:=StqFastTypeAmoCause.port p) in *.
 set (l:=NpcDeepStaTlbPrfPort.lane u).
 pose proof (NpcDeepStaTlbPrfPort.circuit u A) as C.
 destruct (NpcDeepStaTlbPrfPort.special u A) as (_&F1&F2&F3).
 pose proof (NpcDeepStaTlbRead.port d st H U false l C F1 F2 F3) as Y.
 pose proof NpcDeepStaTlbBypass.checked as G. cbv zeta in G. rewrite forallb_forall in G.
 specialize (G u ltac:(apply in_seq;lia)).
 assert (R:proper 7 (NpcDeepStaTlbBypass.source7 u)).
 { split;[exact (proj1 C)|change (0<=151 /\ 151+7<=165 /\ 165<2^32);lia]. }
 destruct (NpcDeepLdIqNetworks.forward _ _ _ _ _ _ H R G) as [B V].
 assert (X:Stq.id (StqStaStage.arg1 p)=id (outp l)) by (unfold l,u;destruct M as [<-|[<-|[<-|[]]]];reflexivity).
 assert (D:index st p=tag st false l) by (unfold l,u;destruct M as [<-|[<-|[<-|[]]]];reflexivity).
 assert (E:enable st p=part st l 125 1) by (unfold l,u;destruct M as [<-|[<-|[<-|[]]]];reflexivity).
 change (word st (Stq.id (StqStaStage.arg1 p)) mod 2^32=value_of st p).
 rewrite X. rewrite Z.mod_small.
 - rewrite Y. unfold NpcDeepStaTlbRead.source,value_of,NpcDeepLdIqNetworks.read. rewrite E,D.
   unfold NpcDeepStaTlbBypass.byp in B. unfold NpcDeepStaTlbBypass.outp in V.
   fold l st in B,V. rewrite B,V. reflexivity.
 - destruct C as (_&_&_&_&_&_&_&_&_&_&_&_&_&O).
   exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ O))).
Qed.
End NpcDeepStaTlbPrfMux.
