From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExMulDispatch HumaDutExMulIssue.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutCsrPathRowLaunch.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBHeldRegister
 HumaDutStqFastGate.
From Huma Require Import HumaDutStqDataPath.
Module StqFastTypeQBWakePlans.
Import ExMulDispatch StqFastTypeQBHeldRegister ExAluEnable StqFastTypeQBWakeBroadcast.
Definition port l:=nth l [ExAluDispatch0.port;ExAluDispatch1.port;ExAluDispatch2.port;ExAluDispatch3.port;ExAluDispatch4.port;ExAluDispatch5.port] ExAluDispatch0.port.
Definition path l:=nth l [ExAluDispatch0.path;ExAluDispatch1.path;ExAluDispatch2.path;ExAluDispatch3.path;ExAluDispatch4.path;ExAluDispatch5.path] ExAluDispatch0.path.
Definition fresh l:=nth l [ExAluDispatch0.fresh;ExAluDispatch1.fresh;ExAluDispatch2.fresh;ExAluDispatch3.fresh;ExAluDispatch4.fresh;ExAluDispatch5.fresh] ExAluDispatch0.fresh.
Definition old l:=nth l [ExAluDispatch0.old;ExAluDispatch1.old;ExAluDispatch2.old;ExAluDispatch3.old;ExAluDispatch4.old;ExAluDispatch5.old] ExAluDispatch0.old.
Definition more l:=nth l [ExAluDispatch0.more;ExAluDispatch1.more;ExAluDispatch2.more;ExAluDispatch3.more;ExAluDispatch4.more;ExAluDispatch5.more] ExAluDispatch0.more.
Definition hitbit l:=nth l [(L 34852 296 932);(L 34856 296 940);(L 34858 296 943);(L 34860 296 946);(L 34862 296 948);(L 34863 296 952)] (L 0 0 0).
Definition matchbit l:=nth l [(L 7247 504 858);(L 7254 504 893);(L 7262 504 928);(L 7270 504 963);(L 7276 504 998);(L 7283 505 10)] (L 0 0 0).
Definition normal l:=nth l [(L 7248 407 362);(L 7255 428 107);(L 7263 448 221);(L 7271 461 202);(L 7277 477 119);(L 7284 492 379)] (L 0 0 0).
Definition route l:=nth l [25;22;20;18;17;16]%nat O.
Definition src l:=CsrPathRowLaunch.b (CsrPathRowLaunch.lane l).
Definition ack l:=live (lane (8+l)).
Definition uop_ l:=uop (port l).
Definition target l:=ExAluIssue.enable (more l).
Lemma circuit l:(l<6)%nat ->
 wired (port l) /\ ExMulDispatch.checked (path l) /\
 ExMulIssue.chosen (pack (path l)) (fire (port l)) (fresh l) (old l) /\
 ExAluIssue.valid (path l) (more l).
Proof.
 intro I.
 destruct l;[exact (conj ExAluDispatch0.connection (conj ExAluDispatch0.captured (conj ExAluDispatch0.chosen ExAluDispatch0.extra_fields)))|].
 destruct l;[exact (conj ExAluDispatch1.connection (conj ExAluDispatch1.captured (conj ExAluDispatch1.chosen ExAluDispatch1.extra_fields)))|].
 destruct l;[exact (conj ExAluDispatch2.connection (conj ExAluDispatch2.captured (conj ExAluDispatch2.chosen ExAluDispatch2.extra_fields)))|].
 destruct l;[exact (conj ExAluDispatch3.connection (conj ExAluDispatch3.captured (conj ExAluDispatch3.chosen ExAluDispatch3.extra_fields)))|].
 destruct l;[exact (conj ExAluDispatch4.connection (conj ExAluDispatch4.captured (conj ExAluDispatch4.chosen ExAluDispatch4.extra_fields)))|].
 destruct l;[exact (conj ExAluDispatch5.connection (conj ExAluDispatch5.captured (conj ExAluDispatch5.chosen ExAluDispatch5.extra_fields)))|].
 lia.
Qed.
Lemma spec l : (l<6)%nat ->
 let a:=path l in let p:=port l in let f:=fresh l in let t:=old l in let k:=target l in
 let y:=StqFastGate.feed (route l) in
 id (issue p)=CsrPathRowLaunch.emit l /\
 tag (lane (8+l))=ReadZero.t (uop_ l) 165 158 /\
 atwidth (src l) 1 /\ atwidth (normal l) 1 /\ proper 1 (ReadZero.t (uop_ l) 165 126) /\
 drives (matchbit l) 1 (la (op (src l)) (tap_expr 1 (ReadZero.t (uop_ l) 165 126))) /\
 drives (ack l) 1 (la (op (matchbit l)) (op (normal l))) /\
 tied a f t (dest a) (id (uop_ l)) 184 158 /\ subfield f 109 1 (id (uop_ l)) 126 /\
 atwidth k 1 /\ drives (hitbit l) 1 (la (op (en p)) (op k)) /\
 StqDataPath.v y=Some (StqDataPath.full (hitbit l) 1) /\
 StqDataPath.a y=StqDataPath.full (dest a) 7 /\ (route l<27)%nat.
Proof. intro I. do 6 (destruct l;[vm_compute;repeat split;auto;try discriminate;try lia|]);lia. Qed.
End StqFastTypeQBWakePlans.
