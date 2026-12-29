T(name,M,q)={my(b=vector(25,i,q)~, r=matrank(M), rb=matrank(matconcat([M,b])));
 if(rb>r, print(name," rank ",r,": b fuori dallo spazio colonne -> ostruzione lineare"); return);
 my(R=matindexrank(M)[1], Mr=vecextract(M,R,"1..125"), br=vecextract(b,R));
 my(c=matindexrank(Mr)[2], d=abs(matdet(vecextract(Mr,"1..",c))), H=mathnfmod(Mr,d), y=matsolve(H,br));
 print(name," rank ",r,", b nello spazio; nel reticolo intero? ", denominator(y)==1);}
