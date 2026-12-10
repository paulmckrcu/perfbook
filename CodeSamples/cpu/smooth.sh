#!/bin/sh
#
# Usage: sh smooth.sh < a.dat > a-smooth.dat
#
# Smooth each value by outputting a point for each input point, but
# assigning x ranges from midpoints between each consecutive pair of raw
# x values.  The y value is obtained by dividing the raw y value by the
# corresponding x range.
#
# The effect is to create a box between the midpoints whose area is
# the raw y value.  The point is to correctly handle data having
# irregular spacing between consecutive x values.

awk '
{
	raw_x[NR] = $1;
	raw_y[NR] = $2;
}

END {
	xmid = (raw_x[1] + raw_x[2]) / 2.0;
	print xmid, raw_y[1] / (raw_x[2] - raw_x[1]);
	xlo = xmid;
	for (i = 2; i < NR; i++) {
		xhi = (raw_x[i] + raw_x[i + 1]) / 2.0;
		xmid = (xhi + xlo) / 2.0;
		print xmid, raw_y[i] / (xhi - xlo);
		xlo = xhi;
	}
	xmid = (raw_x[NR] + xlo) / 2.0;
	print xmid, raw_y[NR] / (raw_x[NR] - xlo);
}'
